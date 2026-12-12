//! The kernel's type checker: bidirectional elaboration of script syntax into
//! core terms.
//!
//! The algorithm is bidirectional type checking (Pierce and Turner, "Local
//! type inference", TOPLAS 2000; Dunfield and Krishnaswami, "Bidirectional
//! typing", CSUR 2021) over normalisation-by-evaluation values, in the shape
//! of Coquand's checker for dependent types. `check` pushes an
//! expected type into lambdas; `infer` synthesises a type at
//! variables, applications and annotations, and a synthesised type fits an
//! expected one when the two are convertible. Names are resolved as they are
//! checked, so the output is a de Bruijn [`Term`].
//!
//! Each global is checked in order and added to the [`Signature`]: its level
//! parameters first, then its type, then its body against that type.
//!
//! Input: a script. Output: the signature of its globals, with their proofs
//! kept so [`crate::recheck()`] can check it again, or the first error.
//!
//! Entry point: [`check_script`].

use std::rc::Rc;

use utilities::error::closest;
use utilities::{Code, Diagnostic, Result, Span};

use crate::conversion::ConversionChecker;
use crate::level::Level;
use crate::nbe::{apply, eval, fst, global_type, quote, BindingVal, Closure, Env, Lvl, Neutral, QuotVal, Val};
use crate::observational::{cast, eq, native_pi, relation_type};
use crate::inductive::{constructor_type, ford, projection_type, recursive_shape, recursor_type, recursor_type_at};
use crate::signature::{Builtins, ConstructorDecl, DataDecl, DataId, Global, GlobalId, GlobalKind, Nested, Param, Signature};
use crate::syntax::{error, item_mentions, parse_script, Item, ItemBody, LevelArg, Primitive, Raw, RawConstructor, RawKind, RawLevel};
use crate::term::{mentions, mentions_global, rename, Binding, Name, Term, TermDisplay};

/// The operators whose result has the type of their operands, so an `@Int`
/// expected chooses `@Int.op` when every operand is a numeral.
const ARITHMETIC_OPERATORS: [&str; 3] = ["+", "-", "*"];

/// Whether `raw` is numerals under arithmetic, such as `2 - 7` or `-3`,
/// whose type is the one around it.
fn numerals_only(raw: &Raw) -> bool {
    match &raw.kind {
        RawKind::Nat(_) => true,
        RawKind::Operator(op, args) => {
            (ARITHMETIC_OPERATORS.contains(&&**op) || &**op == "neg") && args.iter().all(numerals_only)
        }
        _ => false,
    }
}

/// Whether numerals under arithmetic negate one, and so are integers.
fn negates(raw: &Raw) -> bool {
    match &raw.kind {
        RawKind::Operator(op, args) => &**op == "neg" || args.iter().any(negates),
        _ => false,
    }
}

/// Check every global of a script, after the prelude's.
/// Inductive declarations in a row, each mentioning a later one of the
/// row, are one mutual block. See Note [Mutual inductive types].
pub fn check_script(src: &str) -> Result<Signature> {
    let mut items = Items::new(src);
    let parsed = parse_script(src)?;
    let data = |item: &Item| matches!(item.body, ItemBody::Data(_));
    let mut i = 0;
    while i < parsed.len() {
        let mut end = i + 1;
        while data(&parsed[i]) && end < parsed.len() && data(&parsed[end]) && parsed[i..end].iter().any(|it| item_mentions(it, &parsed[end].name)) {
            end += 1;
        }
        items.check_block(&parsed[i..end])?;
        i = end;
    }
    Ok(items.finish())
}

/// Check items one at a time, after the prelude's: the frontend's modules,
/// elaborated in memory (#634), where a rejected item does not end the run.
/// `src` is the text the items' spans point into.
pub struct Items<'s> {
    checker: Checker<'s>,
}

impl<'s> Items<'s> {
    pub fn new(src: &'s str) -> Items<'s> {
        let mut sig = Signature::new();
        crate::prelude::load(&mut sig, |sig, item| {
            let mut checker = Checker { src: crate::prelude::SOURCE, sig: std::mem::take(sig), settle_levels: false, suggest: true };
            let checked = checker.check_item(item);
            *sig = checker.sig;
            checked
        });
        Items { checker: Checker { src, sig, settle_levels: false, suggest: true } }
    }

    /// A level a spine leaves free takes its least value, 0, as the
    /// frontend settles a level nothing fixes; for items the elaborator
    /// builds from checked source. See Note [Levels from the checker].
    pub fn settling_free_levels(mut self) -> Items<'s> {
        self.checker.settle_levels = true;
        self
    }

    /// An unknown name is reported without a did-you-mean: for items the
    /// elaborator builds, where no one reads the help and finding the
    /// nearest of every name in the signature costs more than the check.
    pub fn without_suggestions(mut self) -> Items<'s> {
        self.checker.suggest = false;
        self
    }

    /// Check `item` and add it to the signature.
    pub fn check(&mut self, item: &Item) -> Result<()> {
        self.checker.check_item(item)
    }

    /// Check inductive declarations that mention each other, as one mutual
    /// block, and add them to the signature. See Note [Mutual inductive types].
    pub fn check_block(&mut self, items: &[Item]) -> Result<()> {
        self.checker.check_block(items)
    }

    /// Record the declared types, by name, that the operations of the
    /// effect label `label` reach. A row that names the label mentions
    /// them. See Note [Computations are strictly positive].
    pub fn set_label_reach(&mut self, label: &str, names: Vec<Name>) {
        let id = self.checker.sig.lookup(label).unwrap_or_else(|| panic!("the label `{label}` is not declared"));
        self.checker.sig.set_label_reach(id, names);
    }

    /// Whether a global is named `name`, the prelude's included.
    pub fn defines(&self, name: &str) -> bool {
        self.checker.sig.lookup(name).is_some()
    }

    pub fn signature(&self) -> &Signature {
        &self.checker.sig
    }

    pub fn finish(self) -> Signature {
        self.checker.sig
    }
}

struct Checker<'s> {
    src: &'s str,
    sig: Signature,
    /// Whether a level no argument fixes is 0 rather than an error.
    settle_levels: bool,
    /// Whether an unknown name's error suggests the nearest known one.
    suggest: bool,
}

/// The variables in scope, outermost first: their names and types, and the
/// environment that evaluates a term in that scope.
struct Context {
    names: Vec<Name>,
    types: Vec<Val>,
    env: Env,
    level_names: Vec<Name>,
    /// The global whose definition is being checked, which a match may call
    /// structurally. See Note [Matches lower to the recursor].
    item: Name,
}

impl Context {
    fn new(level_names: Vec<Name>) -> Context {
        Context {
            names: Vec::new(),
            types: Vec::new(),
            env: Env::new(),
            level_names,
            item: "".into(),
        }
    }

    fn depth(&self) -> Lvl {
        self.types.len() as Lvl
    }

    /// Bind a variable of type `ty` with no value.
    fn bind(&mut self, name: Name, ty: Val) {
        self.env = self.env.extend(Val::var(self.depth()));
        self.names.push(name);
        self.types.push(ty);
    }

    /// Bind a variable of type `ty` that stands for `val`.
    fn define(&mut self, name: Name, ty: Val, val: Val) {
        self.env = self.env.extend(val);
        self.names.push(name);
        self.types.push(ty);
    }
}

// ## Globals

impl Checker<'_> {
    fn error(&self, code: Code, span: Span, msg: impl Into<String>) -> Diagnostic {
        error(self.src, code, span, msg)
    }

    fn check_block(&mut self, items: &[Item]) -> Result<()> {
        let [first, rest @ ..] = items else { return Ok(()) };
        if rest.is_empty() {
            return self.check_item(first);
        }
        if let Some(item) = items.iter().find(|i| !matches!(i.body, ItemBody::Data(_))) {
            return Err(self.error(Code::Unsupported, item.span, "only inductive types are declared together, as a mutual block"));
        }
        let level_names: Vec<Name> = first.level_params.iter().map(|(n, _)| n.clone()).collect();
        for item in items {
            if self.sig.lookup(&item.name).is_some_and(|id| !self.sig.is_prelude(id)) {
                return Err(self.error(Code::DuplicateSymbol, item.span, format!("`{}` is already defined", item.name)));
            }
            let names: Vec<Name> = item.level_params.iter().map(|(n, _)| n.clone()).collect();
            if names != level_names {
                return Err(self.error(Code::Unsupported, item.span, "the types of a mutual block must have the same level parameters"));
            }
        }
        for (i, (name, span)) in first.level_params.iter().enumerate() {
            if level_names[..i].contains(name) {
                return Err(self.error(Code::DuplicateSymbol, *span, format!("level `{name}` is bound twice")));
            }
        }
        self.check_data(&items.iter().collect::<Vec<_>>(), level_names)
    }

    fn check_item(&mut self, item: &Item) -> Result<()> {
        if self.sig.lookup(&item.name).is_some_and(|id| !self.sig.is_prelude(id)) {
            return Err(self.error(Code::DuplicateSymbol, item.span, format!("`{}` is already defined", item.name)));
        }
        let mut level_names: Vec<Name> = Vec::new();
        for (name, span) in &item.level_params {
            if level_names.contains(name) {
                return Err(self.error(Code::DuplicateSymbol, *span, format!("level `{name}` is bound twice")));
            }
            level_names.push(name.clone());
        }
        if let ItemBody::Data(_) = &item.body {
            return self.check_data(&[item], level_names);
        }
        let mut ctx = Context::new(level_names.clone());
        ctx.item = item.name.clone();
        let (ty, _) = self.check_type(&mut ctx, &item.ty)?;
        let kind = match &item.body {
            ItemBody::Definition(body) => {
                let expected = eval(&self.sig, &ctx.env, &ty);
                GlobalKind::Definition(Rc::new(self.check(&mut ctx, body, &expected)?))
            }
            ItemBody::Axiom => GlobalKind::Axiom,
            ItemBody::Data(_) => unreachable!("handled above"),
        };
        self.sig.add(Global {
            name: item.name.clone(),
            level_params: level_names,
            ty: Rc::new(ty),
            kind,
        });
        Ok(())
    }
}

// ## Inductive declarations

impl Checker<'_> {
    /// Reject a name a declaration would introduce twice.
    fn fresh_global(&self, name: &str, span: Span, taken: &[Name]) -> Result<()> {
        if self.sig.lookup(name).is_some_and(|id| !self.sig.is_prelude(id)) || taken.iter().any(|t| &**t == name) {
            return Err(self.error(Code::DuplicateSymbol, span, format!("`{name}` is already defined")));
        }
        Ok(())
    }

    // Rule [Data-Form]
    // Rule [Data-Mutual]
    /// Check inductive declarations that may mention each other: one alone,
    /// or the members of a mutual block, which share their uniform
    /// parameters. See Note [Mutual inductive types].
    fn check_data(&mut self, items: &[&Item], level_names: Vec<Name>) -> Result<()> {
        let ctors_of = |item: &Item| -> Vec<RawConstructor> {
            match &item.body {
                ItemBody::Data(ctors) => ctors.clone(),
                _ => unreachable!("a block holds inductive declarations only"),
            }
        };
        let mut formers: Vec<(Term, Vec<Param>, Level)> = Vec::new();
        for item in items {
            let mut ctx = Context::new(level_names.clone());
            let (ty, _) = self.check_type(&mut ctx, &item.ty)?;
            let mut params = Vec::new();
            let mut result = &ty;
            while let Term::Pi(b) = result {
                params.push(Param {
                    name: b.name.clone(),
                    ty: b.dom.clone(),
                    level: b.dom_level.clone(),
                });
                result = &b.cod;
            }
            let Term::Sort(level) = result.clone() else {
                return Err(self.error(
                    Code::Unsupported,
                    item.ty.span,
                    "an inductive type's signature must end in `@Type l` after its parameters and indices",
                ));
            };
            if !level.is_nonzero() {
                return Err(self.error(
                    Code::Unsupported,
                    item.ty.span,
                    "inductive propositions are not supported: the type must be in `@Type l` with `l >= 1`",
                ));
            }
            formers.push((ty, params, level));
        }
        let uniform = items.iter().zip(&formers).map(|(item, (_, params, _))| uniform_params(params, &ctors_of(item))).min().unwrap_or(0);
        let shared = |a: &[Param], b: &[Param]| a.iter().zip(b).all(|(x, y)| x.ty == y.ty && x.level.equal(&y.level));
        for (item, (_, params, level)) in items.iter().zip(&formers).skip(1) {
            if !level.equal(&formers[0].2) {
                return Err(self.error(Code::Unsupported, item.ty.span, "the types of a mutual block must live in one universe"));
            }
            if !shared(&formers[0].1[..uniform], &params[..uniform]) {
                return Err(self.error(
                    Code::Unsupported,
                    item.ty.span,
                    format!("the types of a mutual block must share their parameters, and `{}` and `{}` do not", items[0].name, item.name),
                ));
            }
        }
        for (item, (_, params, _)) in items.iter().zip(&formers) {
            for (i, index) in params[uniform..].iter().enumerate() {
                if (0..i as u32).any(|v| mentions(&index.ty, v)) {
                    return Err(self.error(
                        Code::Unsupported,
                        item.ty.span,
                        format!("the type of index `{}` may depend on the parameters, not on earlier indices", index.name),
                    ));
                }
                if !index.level.is_nonzero() {
                    return Err(self.error(
                        Code::Unsupported,
                        item.ty.span,
                        format!("index `{}` must be data, in `@Type l` with `l >= 1`, not a proof", index.name),
                    ));
                }
            }
        }

        // Constructor `Tag` of `D` is the global `D.Tag`, its projections
        // `D.eq_Tag_f` for field `f`, or `D.eq_Tag_argN` for the unnamed
        // `N`th field, and its recursor `D.elim`.
        let ctor_name = |item: &Item, c: &RawConstructor| -> Name { format!("{}.{}", item.name, c.name).into() };
        let projection_name = |item: &Item, c: &RawConstructor, j: usize| -> Name {
            match &*c.fields[j].0 {
                "_" => format!("{}.eq_{}_arg{}", item.name, c.name, j + 1).into(),
                field => format!("{}.eq_{}_{field}", item.name, c.name).into(),
            }
        };
        let recursor_name = |item: &Item| -> Name { format!("{}.elim", item.name).into() };
        let mut taken: Vec<Name> = Vec::new();
        for (item, (ty, _, _)) in items.iter().zip(&formers) {
            self.fresh_global(&item.name, item.span, &taken)?;
            taken.push(item.name.clone());
            self.fresh_global(&recursor_name(item), item.span, &taken)?;
            taken.push(recursor_name(item));
            let ctors = ctors_of(item);
            for c in &ctors {
                self.fresh_global(&ctor_name(item, c), c.span, &taken)?;
                taken.push(ctor_name(item, c));
            }
            for c in ctors.iter().filter(|_| matches!(ty, Term::Pi(_))) {
                for j in 0..c.fields.len() {
                    let name = projection_name(item, c, j);
                    self.fresh_global(&name, c.span, &taken)?;
                    taken.push(name);
                }
            }
        }

        // The type formers first: a constructor's fields may mention any
        // member of the block.
        let mut datas = Vec::new();
        for (item, (ty, params, level)) in items.iter().zip(&formers) {
            let data = self.sig.add_data(DataDecl {
                global: self.sig.next_global(),
                params: params.clone(),
                uniform,
                level: level.clone(),
                constructors: Vec::new(),
                projections: Vec::new(),
                recursor: GlobalId::MAX,
                block: Rc::new([]),
                nested: Rc::new([]),
            });
            self.sig.add(Global {
                name: item.name.clone(),
                level_params: level_names.clone(),
                ty: Rc::new(ty.clone()),
                kind: GlobalKind::Data(data),
            });
            datas.push(data);
        }
        let block: Rc<[DataId]> = datas.iter().copied().collect();
        for &data in &datas {
            self.sig.data_mut(data).block = block.clone();
        }
        let mut keys: Vec<NestedKey> = Vec::new();
        for ((item, (ty, _, level)), &data) in items.iter().zip(&formers).zip(&datas) {
            let ctors = ctors_of(item);
            for (index, c) in ctors.iter().enumerate() {
                let mut decl = self.check_constructor(data, &level_names, level, c, &mut keys)?;
                decl.global = self.sig.next_global();
                self.sig.data_mut(data).constructors.push(decl);
                let ty = constructor_type(self.sig.data(data), level_names.len(), index);
                self.sig.add(Global {
                    name: ctor_name(item, c),
                    level_params: level_names.clone(),
                    ty: Rc::new(ty),
                    kind: GlobalKind::Constructor(data, index),
                });
            }
            // A type without parameters is equal only to itself, so its
            // projections would say nothing.
            for (index, c) in ctors.iter().enumerate().filter(|_| matches!(ty, Term::Pi(_))) {
                for j in 0..c.fields.len() {
                    let ty = projection_type(self.sig.data(data), level_names.len(), index, j);
                    let id = self.sig.next_global();
                    self.sig.data_mut(data).projections.push(id);
                    self.sig.add(Global {
                        name: projection_name(item, c, j),
                        level_params: level_names.clone(),
                        ty: Rc::new(ty),
                        kind: GlobalKind::Projection(data, index, j),
                    });
                }
            }
        }

        // See Note [Nested occurrences].
        let nested = nested_occurrences(&self.sig, &block).map_err(|why| self.error(Code::Unsupported, items[0].span, why))?;
        assert!(keys.iter().zip(nested.iter()).all(|(k, n)| k.0 == n.data && *k.1 == *n.levels && k.2 == n.args), "the nested occurrences are found in one order");
        let nested: Rc<[Nested]> = nested.into();
        for &data in &datas {
            self.sig.data_mut(data).nested = nested.clone();
        }
        let nested_name = |k: usize| -> Name { format!("{}.elim_{}", items[0].name, k + 1).into() };
        for k in 0..nested.len() {
            self.fresh_global(&nested_name(k), items[0].span, &taken)?;
        }

        // One motive level per member of the block.
        let members = datas.len() + nested.len();
        let mut recursor_levels = level_names.clone();
        for j in 0..members {
            let mut motive: Name = if j == 0 { "m".into() } else { format!("m{}", j + 1).into() };
            while recursor_levels.contains(&motive) {
                motive = format!("{motive}2").into();
            }
            recursor_levels.push(motive);
        }
        for (position, (item, &data)) in items.iter().zip(&datas).enumerate() {
            let ty = recursor_type(&self.sig, data, level_names.len());
            self.sig.data_mut(data).recursor = self.sig.next_global();
            self.sig.add(Global {
                name: recursor_name(item),
                level_params: recursor_levels.clone(),
                ty: Rc::new(ty),
                kind: GlobalKind::Recursor(data, position),
            });
        }
        let mut with_recursors: Vec<Nested> = nested.to_vec();
        for (k, n) in with_recursors.iter_mut().enumerate() {
            let position = datas.len() + k;
            let ty = recursor_type_at(&self.sig, datas[0], position, level_names.len());
            n.recursor = self.sig.next_global();
            self.sig.add(Global {
                name: nested_name(k),
                level_params: recursor_levels.clone(),
                ty: Rc::new(ty),
                kind: GlobalKind::Recursor(datas[0], position),
            });
        }
        let nested: Rc<[Nested]> = with_recursors.into();
        for &data in &datas {
            self.sig.data_mut(data).nested = nested.clone();
        }
        Ok(())
    }

    fn check_constructor(&self, data: DataId, level_names: &[Name], level: &Level, c: &RawConstructor, keys: &mut Vec<NestedKey>) -> Result<ConstructorDecl> {
        let decl = self.sig.data(data);
        let (np, u) = (decl.params.len(), decl.uniform);
        let data_name = &self.sig.global(decl.global).name;
        // Each member of the block, as its type former and its parameter count.
        let members: Vec<(GlobalId, usize)> = decl.block.iter().map(|d| (self.sig.data(*d).global, self.sig.data(*d).params.len())).collect();
        let mentions_block = |t: &Term| members.iter().any(|(g, _)| mentions_global(t, *g));
        let occurs = match members.len() {
            1 => format!("`{data_name}` may only occur as the result of a field's type or of a computation whose effects do not mention it, applied to its own parameters, or nested in a type declared before it, a pair or a builtin container"),
            _ => format!("the types of `{data_name}`'s block may only occur as the result of a field's type or of a computation whose effects do not mention them, applied to their own parameters, or nested in a type declared before them, a pair or a builtin container"),
        };
        // The fields see the uniform parameters only; the indices are what the
        // constructor's result fixes.
        let mut ctx = Context::new(level_names.to_vec());
        for p in &decl.params[..u] {
            let ty = self.eval(&ctx, &p.ty);
            ctx.bind(p.name.clone(), ty);
        }
        let mut surface = Vec::new();
        let mut recursive = Vec::new();
        for (i, (name, raw)) in c.fields.iter().enumerate() {
            // An unnamed field gets a positional name, for printing the
            // recursor's type.
            let name: Name = if &**name == "_" { format!("f{i}").into() } else { name.clone() };
            let (ty, field_level) = self.check_type(&mut ctx, raw)?;
            if !field_level.leq(level) {
                return Err(self.error(
                    Code::TypeMismatch,
                    raw.span,
                    format!("this field is too large for the type's universe `{}`", self.show(&ctx, &Val::Sort(level.clone()))),
                ));
            }
            let ty_val = self.eval(&ctx, &ty);
            // Rule [Positivity-Restricted]
            // See Note [Strict positivity, restricted].
            // See Rule [Positivity-Eff]. See Rule [Positivity-Former].
            let target = classify_field(&self.sig, &ty, &members, keys, u, (u + i) as u32);
            if target.is_none() && mentions_block(&ty) && !plain_field(&self.sig, &ty, &members, u, (u + i) as u32) {
                return Err(self.error(Code::Unsupported, raw.span, occurs.clone()));
            }
            surface.push(Param {
                name: name.clone(),
                ty: Rc::new(ty),
                level: field_level,
            });
            recursive.push(target);
            ctx.bind(name, ty_val);
        }
        let indices: Vec<Rc<Term>> = match &c.result {
            None if u < np => {
                return Err(self.error(
                    Code::Unsupported,
                    c.span,
                    format!("a constructor of the indexed family `{data_name}` must state its result: `{}: {{fields}} -> {data_name} ...`", c.name),
                ));
            }
            None => Vec::new(),
            Some(raw) => {
                let (ty, _) = self.check_type(&mut ctx, raw)?;
                let ty_val = self.eval(&ctx, &ty);
                // The indices as written when the result is `D` applied
                // directly, so they keep their proofs; read back otherwise.
                let written = spine(&ty);
                let ty_val = ty_val.force(&self.sig).clone();
                let indices: Vec<Rc<Term>> = match &ty_val {
                    Val::Data(_) if is_data_at_own_params(&ty_val, data, np, u) && written.len() == np && head(&ty) == Some(decl.global) => {
                        written[u..].iter().map(|y| Rc::new((*y).clone())).collect()
                    }
                    Val::Data(d) if is_data_at_own_params(&ty_val, data, np, u) => {
                        d.params[u..].iter().map(|y| Rc::new(quote(&self.sig, ctx.depth(), y))).collect()
                    }
                    _ => {
                        return Err(self.error(
                            Code::TypeMismatch,
                            raw.span,
                            format!("a constructor's result must be `{data_name}` at its own parameters"),
                        ));
                    }
                };
                if indices.iter().any(|y| mentions_block(y)) {
                    return Err(self.error(Code::Unsupported, raw.span, format!("an index may not mention `{data_name}`")));
                }
                indices
            }
        };

        let (fields, recursive) = ford(decl, &surface, recursive, &indices);
        Ok(ConstructorDecl {
            name: c.name.clone(),
            global: GlobalId::MAX,
            fields,
            recursive,
            surface,
            indices,
        })
    }
}

/// `(x y: A) -> R x y -> @cast (P (@qin x)) (P (@qin y)) _ (f x) ~ f y`: the
/// method `f` sends related representatives to equal results.
pub(crate) fn respect_type(quot: Rc<QuotVal>, p: Val, f: Val, level: Level) -> Val {
    let outer = quot.clone();
    native_pi("x", outer.carrier.clone(), outer.level.clone(), Level::Zero, move |_, x| {
        let (quot, p, f, level) = (quot.clone(), p.clone(), f.clone(), level.clone());
        native_pi("y", quot.carrier.clone(), quot.level.clone(), Level::Zero, move |sig, y| {
            let related = apply(sig, apply(sig, quot.relation.clone(), x.clone()), y.clone());
            let px = apply(sig, p.clone(), Val::QIn(Rc::new(x.clone())));
            let py = apply(sig, p.clone(), Val::QIn(Rc::new(y.clone())));
            let moved = cast(sig, px, py.clone(), Val::Irrelevant, apply(sig, f.clone(), x.clone()));
            let goal = eq(sig, level.clone(), py, moved, apply(sig, f.clone(), y));
            native_pi("_", related, Level::Zero, Level::Zero, move |_, _| goal.clone())
        })
    })
}

/// The types of the proofs that `r` is an equivalence on `a : @Type level`:
/// `(x: A) -> R x x`, `(x y: A) -> R x y -> R y x` and
/// `(x y z: A) -> R x y -> R y z -> R x z`.
pub(crate) fn equivalence_laws(a: &Val, r: &Val, level: &Level) -> [Val; 3] {
    let r0 = r.clone();
    let rel = Rc::new(move |sig: &Signature, x: Val, y: Val| apply(sig, apply(sig, r0.clone(), x), y));

    let r1 = rel.clone();
    let reflexive = native_pi("x", a.clone(), level.clone(), Level::Zero, move |sig, x| r1(sig, x.clone(), x));

    let (a2, l2, r2) = (a.clone(), level.clone(), rel.clone());
    let symmetric = native_pi("x", a.clone(), level.clone(), Level::Zero, move |_, x| {
        let r2 = r2.clone();
        native_pi("y", a2.clone(), l2.clone(), Level::Zero, move |sig, y| {
            let forward = r2(sig, x.clone(), y.clone());
            let back = r2(sig, y, x.clone());
            native_pi("_", forward, Level::Zero, Level::Zero, move |_, _| back.clone())
        })
    });

    let (a3, l3, rel3) = (a.clone(), level.clone(), rel);
    let transitive = native_pi("x", a.clone(), level.clone(), Level::Zero, move |_, x| {
        let (a3, l3, rel3) = (a3.clone(), l3.clone(), rel3.clone());
        native_pi("y", a3.clone(), l3.clone(), Level::Zero, move |_, y| {
            let (x, rel3) = (x.clone(), rel3.clone());
            native_pi("z", a3.clone(), l3.clone(), Level::Zero, move |sig, z| {
                let (xy, yz, xz) = (rel3(sig, x.clone(), y.clone()), rel3(sig, y.clone(), z.clone()), rel3(sig, x.clone(), z));
                native_pi("_", xy, Level::Zero, Level::Zero, move |_, _| {
                    let xz = xz.clone();
                    native_pi("_", yz.clone(), Level::Zero, Level::Zero, move |_, _| xz.clone())
                })
            })
        })
    });
    [reflexive, symmetric, transitive]
}

/// The global at the head of an application spine, if it is one.
pub(crate) fn head(t: &Term) -> Option<GlobalId> {
    let mut t = t;
    while let Term::App(f, _) = t {
        t = f;
    }
    match t {
        Term::Global(id, _) => Some(*id),
        _ => None,
    }
}

/// `ty` is `D p0 ... pn` with each `pi` the parameter variable at level `i`.
/// `ty` is `D` applied to its own uniform parameters (the first `uniform`
/// of `params`), at any indices.
pub(crate) fn is_data_at_own_params(ty: &Val, data: DataId, params: usize, uniform: usize) -> bool {
    let Val::Data(d) = ty else { return false };
    let own = |(i, p): (usize, &Val)| matches!(p, Val::Neutral(n) if matches!(**n, Neutral::Var(l) if l as usize == i));
    d.data == data && d.params.len() == params && d.params[..uniform].iter().enumerate().all(own)
}

// Rule [Positivity-Branching]
/// Which member of the block `members` (each a type former and its
/// parameter count) a field's type `ty`, over the uniform parameters and the
/// fields before it (`depth` binders in all), is a recursive occurrence of:
/// `(a_1: A_1) -> ... -> (a_k: A_k) -> D params ys`, with the uniform
/// parameters passed through as themselves and no member of the block in
/// any `A_i` or index `y`. The check is syntactic, so it agrees with what
/// the recursor's generator reads off the field.
/// See Note [Mutual inductive types].
pub(crate) fn recursive_field(ty: &Term, members: &[(GlobalId, usize)], uniform: usize, depth: u32) -> Option<usize> {
    let (binders, body) = recursive_shape(ty);
    let k = binders.len() as u32;
    let args = spine(body);
    let own = |(p, a): (usize, &&Term)| matches!(a, Term::Var(v) if *v == depth + k - 1 - p as u32);
    let mentions_block = |t: &Term| members.iter().any(|(g, _)| mentions_global(t, *g));
    let target = members.iter().position(|(g, n)| head(body) == Some(*g) && args.len() == *n)?;
    let ok = args[..uniform].iter().enumerate().all(own)
        && !args[uniform..].iter().any(|a| mentions_block(a))
        && !binders.iter().any(|b| mentions_block(&b.dom));
    ok.then_some(target)
}

/// How a builtin type former holds one of its arguments.
/// See Note [Builtin formers and pairs are strictly positive].
#[derive(Clone, Copy)]
enum Holds {
    /// Strictly positively, as a container holds its elements.
    Positive,
    /// Not at all: a location's argument types the store at its address.
    Location,
    /// As something the block may not occur in, such as a size.
    Never,
}

/// The builtin type formers the elaborator postulates that take a type,
/// and how each holds each argument. The frontend's builtin table agrees
/// but for a tensor's size, which holds no value.
/// See Note [Builtin formers and pairs are strictly positive].
const BUILTIN_FORMERS: &[(&str, &[Holds])] = &[
    ("@Vec", &[Holds::Positive]),
    ("@Future", &[Holds::Positive]),
    ("@Tensor", &[Holds::Never, Holds::Positive]),
    ("@Chan", &[Holds::Location]),
    ("@TVar", &[Holds::Location]),
];

// Rule [Positivity-Eff]
// Rule [Positivity-Former]
/// Whether a field's type `ty`, over the uniform parameters and the fields
/// before it (`depth` binders in all), holds the block `members` strictly
/// positively in a shape the recursor gives no induction hypothesis for:
/// the result of a computation, `@Comp r X` or `@Eff r X`, whose row `r`
/// neither mentions the block nor has a label whose operations reach it;
/// a component of a pair; an element of a builtin container (`@Vec X`); a
/// builtin location's argument (`@TVar X`), wherever the block is in it; or
/// an argument of a declared type without indices whose fields at that
/// argument hold the block so, read as a greatest fixpoint. `X` is any of
/// these or a recursive occurrence (`recursive_field`), behind arrows whose
/// domains do not mention the block. The formers are recognised by name and
/// kind and never unfolded. Such a field is a plain field for the
/// recursor. See Note [Computations are strictly positive].
pub(crate) fn plain_field(sig: &Signature, ty: &Term, members: &[(GlobalId, usize)], uniform: usize, depth: u32) -> bool {
    positive(sig, ty, members, uniform, depth, &mut Vec::new())
}

/// Whether `ty`, at `depth` binders, holds the block only strictly
/// positively; `seen` are the declared types, at their arguments, already
/// assumed to. See [`plain_field`].
fn positive(sig: &Signature, ty: &Term, members: &[(GlobalId, usize)], uniform: usize, depth: u32, seen: &mut Vec<NestedKey>) -> bool {
    let mentions_block = |t: &Term| members.iter().any(|(g, _)| mentions_global(t, *g));
    if !mentions_block(ty) {
        return true;
    }
    match ty {
        Term::Pi(b) => !mentions_block(&b.dom) && positive(sig, &b.cod, members, uniform, depth + 1, seen),
        // A pair's second component may not depend on a first that holds
        // the block.
        Term::Sigma(b) => {
            !(mentions_block(&b.dom) && mentions(&b.cod, 0))
                && positive(sig, &b.dom, members, uniform, depth, seen)
                && positive(sig, &b.cod, members, uniform, depth + 1, seen)
        }
        _ if recursive_field(ty, members, uniform, depth).is_some() => true,
        _ => {
            let Some(former) = head(ty) else { return false };
            let args = spine(ty);
            let global = sig.global(former);
            match (&*global.name, &global.kind) {
                ("@Comp", GlobalKind::Definition(_)) | ("@Eff", GlobalKind::Axiom) => {
                    args.len() == 2
                        && !mentions_block(args[0])
                        && !row_reaches(sig, args[0], members)
                        && positive(sig, args[1], members, uniform, depth, seen)
                }
                (name, GlobalKind::Axiom) => {
                    let Some((_, holds)) = BUILTIN_FORMERS.iter().find(|(n, _)| *n == name) else { return false };
                    holds.len() == args.len()
                        && holds.iter().zip(&args).all(|(h, a)| match h {
                            Holds::Positive => positive(sig, a, members, uniform, depth, seen),
                            Holds::Location => true,
                            Holds::Never => !mentions_block(a),
                        })
                }
                (_, GlobalKind::Data(f)) if members.iter().all(|(m, _)| *m != former) => {
                    holds_positively(sig, *f, ty, members, uniform, depth, seen)
                }
                _ => false,
            }
        }
    }
}

/// Whether declared type `f`, applied as `ty` at `depth` binders, holds the
/// block strictly positively: each of its constructors' fields does at
/// `ty`'s arguments. A type already in `seen` is assumed to, which reads
/// the check as a greatest fixpoint, so `List a` holds `a` through its own
/// `List a`. The arguments may mention the uniform parameters only.
fn holds_positively(sig: &Signature, f: DataId, ty: &Term, members: &[(GlobalId, usize)], uniform: usize, depth: u32, seen: &mut Vec<NestedKey>) -> bool {
    let mut at = ty;
    while let Term::App(g, _) = at {
        at = g;
    }
    let Term::Global(_, levels) = at else { return false };
    let decl = sig.data(f);
    let args = spine(ty);
    if decl.uniform != decl.params.len() || args.len() != decl.params.len() {
        return false;
    }
    let gap = depth - uniform as u32;
    let mut strengthened = Vec::new();
    for a in args {
        let escapes = std::cell::Cell::new(false);
        let t = rename(a, 0, &|v| {
            if v < gap {
                escapes.set(true);
                v
            } else {
                v - gap
            }
        });
        if escapes.get() {
            return false;
        }
        strengthened.push(Rc::new(t));
    }
    let key: NestedKey = (f, levels.clone(), strengthened);
    if seen.contains(&key) {
        return true;
    }
    if seen.len() >= NESTED_LIMIT {
        return false;
    }
    let own: Rc<[Level]> = (0..sig.global(members[0].0).level_params.len() as u32).map(Level::Param).collect();
    let params = (0..uniform as Lvl).fold(Env::with_levels(own), |env, l| env.extend(Val::var(l)));
    let arg_vals: Vec<Val> = key.2.iter().map(|a| eval(sig, &params, a)).collect();
    seen.push(key);
    decl.constructors.iter().all(|c| {
        c.surface.iter().enumerate().all(|(i, field)| {
            let env = arg_vals.iter().cloned().chain((0..i as Lvl).map(|j| Val::var(uniform as Lvl + j)));
            let env = env.fold(Env::with_levels(levels.clone()), |env, v| env.extend(v));
            let field_ty = quote(sig, (uniform + i) as Lvl, &eval(sig, &env, &field.ty));
            positive(sig, &field_ty, members, uniform, (uniform + i) as u32, seen)
        })
    })
}

/// Whether a label of the row `row` has operations that reach a member of
/// the block `members`, by the reach the elaborator records for it.
/// See Note [Computations are strictly positive].
fn row_reaches(sig: &Signature, row: &Term, members: &[(GlobalId, usize)]) -> bool {
    let mut labels = std::collections::BTreeSet::new();
    crate::term::globals(row, &mut labels);
    labels.into_iter().any(|l| {
        let reach = sig.label_reach(l);
        members.iter().any(|(m, _)| reach.contains(&sig.global(*m).name))
    })
}

// Rule [Data-Nested]
/// A nested occurrence as it is found: the nested type, its levels and its
/// arguments over the block's uniform parameters.
/// See Note [Nested occurrences].
pub(crate) type NestedKey = (DataId, Rc<[Level]>, Vec<Rc<Term>>);

/// Which member of the block a field's type `ty` (over the uniform
/// parameters and the fields before it, `depth` binders in all) is a
/// recursive occurrence of: a declaration of the block (`members`, each a
/// type former and its parameter count), or a nested occurrence, which is
/// added to `keys` when it is new and is at position `members.len()` plus
/// its place there. See Note [Nested occurrences].
pub(crate) fn classify_field(sig: &Signature, ty: &Term, members: &[(GlobalId, usize)], keys: &mut Vec<NestedKey>, uniform: usize, depth: u32) -> Option<usize> {
    if let Some(target) = recursive_field(ty, members, uniform, depth) {
        return Some(target);
    }
    let mentions_block = |t: &Term| members.iter().any(|(g, _)| mentions_global(t, *g));
    let (binders, body) = recursive_shape(ty);
    if binders.iter().any(|b| mentions_block(&b.dom)) {
        return None;
    }
    let mut head = body;
    while let Term::App(f, _) = head {
        head = f;
    }
    let Term::Global(g, levels) = head else { return None };
    let GlobalKind::Data(f) = sig.global(*g).kind else { return None };
    let nested = sig.data(f);
    let args = spine(body);
    if members.iter().any(|(m, _)| m == g) || nested.uniform != nested.params.len() || args.len() != nested.params.len() {
        return None;
    }
    if !args.iter().any(|a| mentions_block(a)) {
        return None;
    }
    // The arguments may mention the uniform parameters only.
    let d = depth + binders.len() as u32;
    let gap = d - uniform as u32;
    let mut strengthened = Vec::new();
    for a in args {
        let escapes = std::cell::Cell::new(false);
        let t = rename(a, 0, &|v| {
            if v < gap {
                escapes.set(true);
                v
            } else {
                v - gap
            }
        });
        if escapes.get() {
            return None;
        }
        strengthened.push(Rc::new(t));
    }
    let key: NestedKey = (f, levels.clone(), strengthened);
    let at = match keys.iter().position(|k| *k == key) {
        Some(at) => at,
        None => {
            keys.push(key);
            keys.len() - 1
        }
    };
    Some(members.len() + at)
}

/// The most nested occurrences one block may have: `F (List a)` in `F a`
/// would otherwise give `F (List (List a))` and so on.
const NESTED_LIMIT: usize = 64;

/// The nested occurrences of the block `block`, whose declarations'
/// constructors are checked, in the order they are found: in the
/// declarations' fields, then in the fields of each occurrence at its
/// arguments. Each constructor of an occurrence has its fields at the
/// occurrence's arguments, read back over the block's uniform parameters.
/// See Note [Nested occurrences].
pub(crate) fn nested_occurrences(sig: &Signature, block: &[DataId]) -> std::result::Result<Vec<Nested>, String> {
    let first = sig.data(block[0]);
    let u = first.uniform;
    let members: Vec<(GlobalId, usize)> = block.iter().map(|d| (sig.data(*d).global, sig.data(*d).params.len())).collect();
    let mentions_block = |t: &Term| members.iter().any(|(g, _)| mentions_global(t, *g));
    let mut keys: Vec<NestedKey> = Vec::new();
    for &d in block {
        for c in &sig.data(d).constructors {
            for (i, field) in c.surface.iter().enumerate() {
                classify_field(sig, &field.ty, &members, &mut keys, u, (u + i) as u32);
            }
        }
    }
    let own: Rc<[Level]> = (0..sig.global(first.global).level_params.len() as u32).map(Level::Param).collect();
    let mut out = Vec::new();
    let mut k = 0;
    while k < keys.len() {
        if keys.len() > NESTED_LIMIT {
            return Err(format!("the block of `{}` nests itself more than {NESTED_LIMIT} ways", sig.global(first.global).name));
        }
        let (f, levels, args) = keys[k].clone();
        let nested = sig.data(f);
        let name = &sig.global(nested.global).name;
        let params = (0..u as Lvl).fold(Env::with_levels(own.clone()), |env, l| env.extend(Val::var(l)));
        let arg_vals: Vec<Val> = args.iter().map(|a| eval(sig, &params, a)).collect();
        let mut constructors = Vec::new();
        for c in &nested.constructors {
            let mut fields = Vec::new();
            let mut recursive = Vec::new();
            for (i, field) in c.surface.iter().enumerate() {
                let env = arg_vals.iter().cloned().chain((0..i as Lvl).map(|j| Val::var(u as Lvl + j)));
                let env = env.fold(Env::with_levels(levels.clone()), |env, v| env.extend(v));
                let ty = quote(sig, (u + i) as Lvl, &eval(sig, &env, &field.ty));
                let target = classify_field(sig, &ty, &members, &mut keys, u, (u + i) as u32);
                if target.is_none() && mentions_block(&ty) && !plain_field(sig, &ty, &members, u, (u + i) as u32) {
                    return Err(format!(
                        "`{name}` holds its parameter other than as the result of a field's type, so it cannot nest the block of `{}`",
                        sig.global(first.global).name
                    ));
                }
                fields.push(Param { name: field.name.clone(), ty: Rc::new(ty), level: field.level.instantiate(&levels) });
                recursive.push(target);
            }
            constructors.push((fields, recursive));
        }
        out.push(Nested { data: f, levels, args, constructors, recursor: GlobalId::MAX });
        k += 1;
    }
    Ok(out)
}

/// The arguments of an application spine.
pub(crate) fn spine(t: &Term) -> Vec<&Term> {
    let mut args = Vec::new();
    let mut t = t;
    while let Term::App(f, a) = t {
        args.push(&**a);
        t = f;
    }
    args.reverse();
    args
}

/// How many leading binders of an inductive type's signature are uniform
/// parameters: every constructor's stated result passes them through as
/// themselves. The rest are indices.
fn uniform_params(params: &[Param], ctors: &[RawConstructor]) -> usize {
    let raw_spine = |r: &Raw| {
        let mut args = Vec::new();
        let mut r = r;
        while let RawKind::App(f, a) = &r.kind {
            args.push((**a).clone());
            r = f;
        }
        args.reverse();
        args
    };
    ctors
        .iter()
        .map(|c| match &c.result {
            None => params.len(),
            Some(result) => {
                let args = raw_spine(result);
                let passes = |(p, a): &(&Param, &Raw)| {
                    let shadowed = c.fields.iter().any(|(f, _)| *f == p.name);
                    !shadowed && matches!(&a.kind, RawKind::Var(n, levels) if *n == p.name && levels.is_empty())
                };
                params.iter().zip(&args).take_while(passes).count()
            }
        })
        .min()
        .unwrap_or(params.len())
}

// Note [Strict positivity, restricted]
//
// An inductive type may appear in its own constructors only where its
// recursor can recurse: as the result of a field's type,
// `(a: A) -> D params ys`, with exactly the declaration's parameters and
// with `D` neither in the domains `A` nor in the indices `ys`. With no Pi in
// front this is a whole field `D params ys`; with one it is an infinitely
// branching node, whose induction hypothesis is a function
// `(a: A) -> P ys (f a)`. Strict positivity proper also allows nested
// occurrences such as `List (D params)`; they need a nested recursor or a
// translation to a mutual family, and are rejected for now (#467). Anything
// that is not positive must be rejected for consistency: a negative
// occurrence gives a fixpoint combinator.

// Note [Computations are strictly positive]
//
// The elaborator writes a function with effects, `A -> <r> D`, as
// `A -> @Comp r D`, where `@Comp` is `D` at the empty row and the postulate
// `@Eff r D` otherwise.
// See Note [Effects as opaque computations].
// So a type whose constructors hold the rest of a
// computation, `Step` in ARESxASYNC, alec's `Pull`, the launcher's `Scan`,
// has itself as the second argument of `@Comp`, and the restricted check
// above would refuse it. The kernel accepts the field
// `(a: A) -> @Comp r (D params ys)`, or `@Eff r (D params ys)`, when neither
// `A` nor `r` mentions the block (#569). The model of `@Eff r` is the free
// monad over the operations of `r`, a container in Abbott, Altenkirch and
// Ghani's sense: `@Eff r X` is a well-founded tree of operations with `X`
// at its leaves, and `X` occurs in it strictly positively. With an
// operation's arguments and results fixed by `r`, a row that does not
// mention `D` leaves `D` in leaf position only; a row that does (an effect
// whose operation returns a `D`) may put it to the left of an arrow, so it
// is refused. A label is a postulate without its operations, so its term
// alone does not say what they mention: the elaborator records, for each
// effect it declares, the declared types its operations reach through the
// module's declarations (`Signature::label_reach`), and a row mentions the
// block when one of its labels reaches a member. The launcher's `Scan` once
// resumed in `Ui`, whose `model` returns the `Model` that holds a `Scan`;
// the row `<Ui, @IO>` did not mention `Scan` as a term, and the kernel
// accepted it until the reach was recorded.
//
// The field is a plain field for the recursor: it has no induction
// hypothesis, since the kernel cannot look inside an `@Eff` to recurse on the
// leaves, and a match on such a value sees the computation alone. The two
// formers are recognised by name and kind, `@Comp` a definition and `@Eff`
// a postulate, and never unfolded for the check: the names are the
// elaborator's own, since a script cannot name a global that starts with
// `@` and the elaborator puts every global of a module under its module's
// name. Interaction trees, the coinductive form of the same model, keep
// `X` strictly positive too, so the rule stands once computations may
// diverge, as `@Di` ones will (#546, #572). The Lean model has branching
// fields but no effects (#467), so the rule is a deviation. See Rule
// [Positivity-Eff].

// Note [Builtin formers and pairs are strictly positive]
//
// The frontend accepts a type that holds itself in a pair, `{ @Int, Opt T }`,
// in a builtin container, `@Vec Json`, or under a location, `@TVar (Opt
// Node)`, by its builtin table.
// See Note [Strict positivity].
// None of these is a recursive field or a nested occurrence
// of a declared type, so the restricted check would refuse them; the kernel
// takes each as a plain field, without an induction hypothesis, when it holds
// the block strictly positively, read compositionally as for a computation:
//
// - A pair `{A, B}` holds what its components hold. It is a product of
//   containers, and a dependent second component is allowed only when the
//   first does not mention the block.
// - `@Vec X`, `@Future X` and `@Tensor n X` are postulated containers: in the
//   model a vector is a finite sequence and a future a value not yet there,
//   each a container in Abbott, Altenkirch and Ghani's sense holding `X` at
//   its positions. A tensor's size is a `@Nat` and holds no value.
// - `@TVar X` and `@Chan X` are locations. Pure code only passes them
//   around; the store at the address is read and written by the operations
//   of `<STM>` and `<Async>`, which the kernel takes as opaque computations
//   (Rule Effect-Postulates), so in the model a location is an address and
//   holds no `X`. A type may then hold a location of itself anywhere.
// - A declared type without indices, `Opt X`, holds `X` when its fields at
//   `X` do, checked by instantiating them as a nested occurrence is, and
//   assuming the type itself holds the block while its own fields are
//   checked, a greatest fixpoint, so `List X` holds
//   `X` through its own `List X`. A computation's result is read the same
//   way, so `A -> <r> List D` is accepted too.
//
// A plain field loses only the induction hypothesis: the recursor with fewer
// hypotheses is the full one with some of them ignored, and the type is the
// initial algebra of a strictly positive functor whichever hypotheses the
// recursor states. The formers are recognised by name and kind, as `@Comp`
// and `@Eff` are, and agree with the frontend's builtin table. The Lean
// model has neither the builtin formers nor such fields (#467). See Rule
// [Positivity-Former].

// ## Bidirectional checking

impl Checker<'_> {
    fn conversion<'a>(&'a self, ctx: &'a mut Context) -> ConversionChecker<'a> {
        ConversionChecker {
            sig: &self.sig,
            types: &mut ctx.types,
        }
    }

    fn eval(&self, ctx: &Context, t: &Term) -> Val {
        eval(&self.sig, &ctx.env, t)
    }

    fn show(&self, ctx: &Context, v: &Val) -> String {
        let term = quote(&self.sig, ctx.depth(), v);
        TermDisplay {
            sig: &self.sig,
            names: &ctx.names,
            level_names: &ctx.level_names,
            term: &term,
        }
        .to_string()
    }

    /// Types print folded; a note gives the head of each unfolded, its
    /// arguments still folded, when that reads differently.
    /// See Note [Glued evaluation].
    fn mismatch(&self, ctx: &Context, span: Span, expected: &Val, found: &Val) -> Diagnostic {
        let (shown_expected, shown_found) = (self.show(ctx, expected), self.show(ctx, found));
        let unfolded = |v: &Val, shown: &str| Some(self.show(ctx, v.force(&self.sig))).filter(|head| head != shown);
        let (head_expected, head_found) = (unfolded(expected, &shown_expected), unfolded(found, &shown_found));
        if matches!(expected.force(&self.sig), Val::Bottom) && head_expected.is_some() {
            return self
                .error(Code::TypeMismatch, span, "this claim is false")
                .with_note(format!("the claim `{shown_expected}` computes to `@Bottom`"))
                .with_note(format!("found a proof of `{shown_found}`"));
        }
        let mut d = self.error(Code::TypeMismatch, span, format!("expected `{shown_expected}`, found `{shown_found}`"));
        if let Some(head) = head_expected {
            d = d.with_note(format!("the expected type computes to `{head}`"));
        }
        if let Some(head) = head_found {
            d = d.with_note(format!("the found type computes to `{head}`"));
        }
        d
    }

    /// Run `k` with `name: ty` in scope.
    fn under<R>(&self, ctx: &mut Context, name: &Name, ty: Val, k: impl FnOnce(&Self, &mut Context) -> R) -> R {
        let env = ctx.env.clone();
        ctx.bind(name.clone(), ty);
        let r = k(self, ctx);
        ctx.names.pop();
        ctx.types.pop();
        ctx.env = env;
        r
    }

    /// Elaborate `raw` as a type, returning its sort.
    fn check_type(&self, ctx: &mut Context, raw: &Raw) -> Result<(Term, Level)> {
        let (t, ty) = self.infer(ctx, raw)?;
        match ty.force(&self.sig).clone() {
            Val::Sort(l) => Ok((t, l)),
            _ if self.is_bool(ctx, &ty) => Ok((self.reflect(t), Level::Zero)),
            other => Err(self.error(
                Code::TypeMismatch,
                raw.span,
                format!("expected a type, found a value of type `{}`", self.show(ctx, &other)),
            )),
        }
    }

    /// Whether `ty` is the prelude's `Bool`.
    fn is_bool(&self, ctx: &mut Context, ty: &Val) -> bool {
        self.is_builtin(ctx, ty, |b| b.bool)
    }

    // Rule [Bool-Reflection]
    /// The proposition a boolean `b` stands for where a type is expected,
    /// `b ~ true`. See Note [Booleans as propositions].
    fn reflect(&self, b: Term) -> Term {
        let builtins = self.sig.builtins().expect("only a script, after the prelude, has a boolean in a type");
        let global = |id| Rc::new(Term::Global(id, Rc::new([])));
        Term::Eq(Level::constant(1), global(builtins.bool), Rc::new(b), global(builtins.true_value))
    }

    // Algorithm [Bidirectional checking]
    fn check(&self, ctx: &mut Context, raw: &Raw, expected: &Val) -> Result<Term> {
        crate::step();
        let term = self.check_relevant(ctx, raw, expected)?;
        // Rule [Proof-Witness]
        // See Note [Proofs evaluate to an irrelevant witness].
        if self.conversion(ctx).is_proposition(expected) && !matches!(term, Term::Proof(_)) {
            return Ok(Term::Proof(Rc::new(term)));
        }
        Ok(term)
    }

    fn check_relevant(&self, ctx: &mut Context, raw: &Raw, expected: &Val) -> Result<Term> {
        match (&raw.kind, expected.force(&self.sig)) {
            // Rule [Fun]
            (RawKind::Lam(name, ann, body), Val::Pi(pi)) => {
                let dom = match ann {
                    Some(ann) => {
                        let (t, _) = self.check_type(ctx, ann)?;
                        let given = self.eval(ctx, &t);
                        if !self.conversion(ctx).conv_type(&given, &pi.dom) {
                            return Err(self.mismatch(ctx, ann.span, &pi.dom, &given));
                        }
                        Some(Rc::new(t))
                    }
                    None => None,
                };
                let body = self.under(ctx, name, pi.dom.clone(), |c, ctx| {
                    let cod = pi.cod.apply(&c.sig, Val::var(ctx.depth() - 1));
                    c.check(ctx, body, &cod)
                })?;
                Ok(Term::Lam(name.clone(), dom, Rc::new(body)))
            }
            (RawKind::Ctor { .. }, _) => {
                let spine = self.constructor_spine(raw)?;
                self.check_relevant(ctx, &spine, expected)
            }
            // Rule [Sigma-Pair]
            (RawKind::Tuple(a, b), Val::Sigma(sigma)) => {
                let a = self.check(ctx, a, &sigma.dom)?;
                let cod = sigma.cod.apply(&self.sig, self.eval(ctx, &a));
                let b = self.check(ctx, b, &cod)?;
                Ok(Term::Pair(Rc::new(a), Rc::new(b)))
            }
            // `x |> @absurd`: at the type expected.
            (RawKind::Prim(Primitive::Absurd, args), _) if matches!(args[0].kind, RawKind::Hole) => {
                let proof = self.check(ctx, &args[1], &Val::Bottom)?;
                let ty = quote(&self.sig, ctx.depth(), expected);
                Ok(Term::Absurd(Rc::new(ty), Rc::new(proof)))
            }
            // Rule [Quot-Intro]
            (RawKind::Prim(Primitive::QIn, args), Val::Quot(q)) => {
                let a = self.check(ctx, &args[0], &q.carrier)?;
                Ok(Term::QIn(Rc::new(a)))
            }
            // Rule [Let]
            (RawKind::Let(name, ann, val, body), _) => {
                let (ty, val) = self.let_binding(ctx, ann.as_deref(), val)?;
                let (ty_val, val_val) = (self.eval(ctx, &ty), self.eval(ctx, &val));
                let env = ctx.env.clone();
                ctx.define(name.clone(), ty_val, val_val);
                let body = self.check(ctx, body, expected);
                ctx.names.pop();
                ctx.types.pop();
                ctx.env = env;
                Ok(Term::Let(name.clone(), Rc::new(ty), Rc::new(val), Rc::new(body?)))
            }
            // A numeral where an `@Int` is expected is `@Int.Pos` of it.
            (RawKind::Nat(n), _) if self.is_builtin(ctx, expected, |b| b.int) => {
                let builtins = self.sig.builtins().expect("the prelude declares `@Int`");
                Ok(Term::app(Term::Global(builtins.int_pos, Rc::new([])), Term::Nat(builtins.nat, *n)))
            }
            (RawKind::Match(scrut, arms), _) => self.check_match(ctx, raw.span, scrut, arms, expected),
            (RawKind::If(c, a, b), _) => {
                let level = self.sort_of(ctx, expected, raw.span)?;
                let then = self.check(ctx, a, expected)?;
                self.if_then_else(ctx, level, expected, c, then, b)
            }
            (RawKind::Operator(op, args), _) => match self.plain_operator(op, args, raw.span) {
                Some(spine) => self.check_relevant(ctx, &spine, expected),
                None => {
                    let (t, found) = self.operator(ctx, raw.span, op, args, Some(expected))?;
                    self.accept(ctx, raw, t, &found, expected)
                }
            },
            _ if self.is_open_spine(ctx, raw) => Ok(self.spine(ctx, raw, Some(expected))?.0),
            _ => {
                let (t, found) = self.infer(ctx, raw)?;
                self.accept(ctx, raw, t, &found, expected)
            }
        }
    }

    /// `t`, elaborated from `raw` with type `found`, where `expected` is
    /// expected: as it is, or as the proposition a boolean stands for.
    fn accept(&self, ctx: &mut Context, raw: &Raw, t: Term, found: &Val, expected: &Val) -> Result<Term> {
        if self.conversion(ctx).conv_type(found, expected) {
            Ok(t)
        } else if matches!(expected.force(&self.sig), Val::Sort(_)) && self.is_bool(ctx, found) {
            if self.conversion(ctx).conv_type(&Val::Sort(Level::Zero), expected) {
                Ok(self.reflect(t))
            } else {
                Err(self.mismatch(ctx, raw.span, expected, &Val::Sort(Level::Zero)))
            }
        } else {
            Err(self.mismatch(ctx, raw.span, expected, found))
        }
    }

    /// The operator `op` applied to `args` as an ordinary application, when
    /// its operands' type does not choose the global: when the script
    /// defines `op` itself, or the prelude has it for one type only.
    /// See Note [Operators resolve by their operands].
    fn plain_operator(&self, op: &Name, args: &[Raw], span: Span) -> Option<Raw> {
        let int_op = format!("@Int.{op}");
        let prelude_op = self.sig.lookup(op).map(|id| self.sig.is_prelude(id));
        let name: Name = match (prelude_op, self.sig.lookup(&int_op).is_some()) {
            (Some(true), true) => return None,
            (None, true) => int_op.into(),
            _ => op.clone(),
        };
        let head = Raw { kind: RawKind::Var(name, Vec::new()), span };
        Some(args.iter().fold(head, |f, a| Raw { kind: RawKind::App(Box::new(f), Box::new(a.clone())), span }))
    }

    /// `op args` where the prelude has `op` on `@Nat` and `@Int`: the one of
    /// the first operand that is not a numeral, or with only numerals, the
    /// `@Int` one when its result is the `@Int` expected.
    /// See Note [Operators resolve by their operands].
    fn operator(&self, ctx: &mut Context, span: Span, op: &Name, args: &[Raw], expected: Option<&Val>) -> Result<(Term, Val)> {
        let mut first = None;
        for (i, a) in args.iter().enumerate() {
            if !numerals_only(a) {
                first = Some((i, self.infer(ctx, a)?));
                break;
            }
        }
        let on_int = match &first {
            Some((_, (_, ty))) => self.is_builtin(ctx, ty, |b| b.int),
            None => {
                args.iter().any(negates)
                    || ARITHMETIC_OPERATORS.contains(&&**op) && expected.is_some_and(|e| self.is_builtin(ctx, e, |b| b.int))
            }
        };
        let name: Name = if on_int { format!("@Int.{op}").into() } else { op.clone() };
        let (mut term, mut ty) = self.infer_var(ctx, span, &name, &[])?;
        for (i, a) in args.iter().enumerate() {
            let Val::Pi(pi) = ty.force(&self.sig).clone() else { unreachable!("an operator of the prelude takes its operands") };
            let arg = match &first {
                Some((j, (t, found))) if *j == i => {
                    if !self.conversion(ctx).conv_type(found, &pi.dom) {
                        return Err(self.mismatch(ctx, a.span, &pi.dom, found));
                    }
                    t.clone()
                }
                _ => self.check(ctx, a, &pi.dom)?,
            };
            ty = pi.cod.apply(&self.sig, self.eval(ctx, &arg));
            term = Term::app(term, arg);
        }
        Ok((term, ty))
    }

    /// `if c => then else alt` at type `ty` in `@Type level`: the prelude's
    /// `@Bool.if`, a definition by `Bool`'s recursor, applied.
    fn if_then_else(&self, ctx: &mut Context, level: Level, ty: &Val, c: &Raw, then: Term, alt: &Raw) -> Result<Term> {
        let builtins = self.sig.builtins().expect("only a script, after the prelude, has an `if`");
        let bool = eval(&self.sig, &Env::new(), &Term::Global(builtins.bool, Rc::new([])));
        let c = self.check(ctx, c, &bool)?;
        let alt = self.check(ctx, alt, ty)?;
        let head = Term::Global(builtins.bool_if, Rc::new([level]));
        let ty = quote(&self.sig, ctx.depth(), ty);
        Ok([ty, c, then, alt].into_iter().fold(head, Term::app))
    }

    /// Whether `ty` is the prelude's type `which`.
    fn is_builtin(&self, ctx: &mut Context, ty: &Val, which: impl Fn(&Builtins) -> GlobalId) -> bool {
        let Some(builtins) = self.sig.builtins() else { return false };
        let builtin = eval(&self.sig, &Env::new(), &Term::Global(which(&builtins), Rc::new([])));
        self.conversion(ctx).conv_type(ty, &builtin)
    }

    fn infer(&self, ctx: &mut Context, raw: &Raw) -> Result<(Term, Val)> {
        crate::step();
        if self.is_open_spine(ctx, raw) {
            return self.spine(ctx, raw, None);
        }
        match &raw.kind {
            // Rule [Nat-Literal]
            RawKind::Nat(n) => {
                let builtins = self.sig.builtins().expect("the prelude declares no numeral");
                let nat = eval(&self.sig, &Env::new(), &Term::Global(builtins.nat, Rc::new([])));
                Ok((Term::Nat(builtins.nat, *n), nat))
            }
            RawKind::Operator(op, args) => match self.plain_operator(op, args, raw.span) {
                Some(spine) => self.infer(ctx, &spine),
                None => self.operator(ctx, raw.span, op, args, None),
            },
            // The motive comes from the type expected.
            RawKind::Match(..) => Err(self.error(
                Code::TypeAnnotationRequired,
                raw.span,
                "the kernel checks a match against a known type, which it abstracts the matched value from",
            )
            .with_help("annotate it, `(e : T)`")),
            // The branches' type is the first's.
            RawKind::If(c, a, b) => {
                let (then, ty) = self.infer(ctx, a)?;
                let level = self.sort_of(ctx, &ty, a.span)?;
                Ok((self.if_then_else(ctx, level, &ty, c, then, b)?, ty))
            }
            RawKind::Hole => Err(self.error(
                Code::TypeAnnotationRequired,
                raw.span,
                "cannot infer this `_`: it stands only for an argument of an application whose type fixes it",
            )),
            RawKind::Var(name, level_args) => self.infer_var(ctx, raw.span, name, level_args),
            // Rule [Univ]
            RawKind::Sort(l) => {
                let l = self.level(ctx, l)?;
                Ok((Term::Sort(l.clone()), Val::Sort(l.succ())))
            }
            // Rule [Pi-Form]
            RawKind::Pi(name, dom, cod) => {
                let binding = self.binding(ctx, name, dom, cod)?;
                let sort = Level::imax(&binding.dom_level, &binding.cod_level);
                Ok((Term::Pi(Rc::new(binding)), Val::Sort(sort)))
            }
            // Rule [Sigma-Form]
            RawKind::Sigma(name, dom, cod) => {
                let binding = self.binding(ctx, name, dom, cod)?;
                let sort = Level::max(&binding.dom_level, &binding.cod_level);
                Ok((Term::Sigma(Rc::new(binding)), Val::Sort(sort)))
            }
            // A pair whose type is not given is the type of pairs, `{A, B}`.
            RawKind::Tuple(a, b) => {
                let binding = self.binding(ctx, &"_".into(), a, b)?;
                let sort = Level::max(&binding.dom_level, &binding.cod_level);
                Ok((Term::Sigma(Rc::new(binding)), Val::Sort(sort)))
            }
            RawKind::Ctor { .. } => {
                let spine = self.constructor_spine(raw)?;
                self.infer(ctx, &spine)
            }
            RawKind::Fst(e) | RawKind::Snd(e) => {
                let (t, ty) = self.infer(ctx, e)?;
                let Val::Sigma(sigma) = ty.force(&self.sig) else {
                    return Err(self.error(
                        Code::TypeMismatch,
                        e.span,
                        format!("projected from a value of type `{}`, which is not a pair", self.show(ctx, &ty)),
                    ));
                };
                let t = Rc::new(t);
                if matches!(raw.kind, RawKind::Fst(_)) {
                    Ok((Term::Fst(t), sigma.dom.clone()))
                } else {
                    let first = fst(&self.sig, self.eval(ctx, &t));
                    Ok((Term::Snd(t), sigma.cod.apply(&self.sig, first)))
                }
            }
            RawKind::Field(e, field) => self.infer_field(ctx, e, field, raw.span),
            RawKind::Lam(name, Some(ann), body) => {
                let (dom, dom_level) = self.check_type(ctx, ann)?;
                let dom_val = self.eval(ctx, &dom);
                let (body, cod, cod_level) = self.under(ctx, name, dom_val.clone(), |c, ctx| {
                    let (body, cod) = c.infer(ctx, body)?;
                    let level = c.conversion(ctx).sort_of(&cod);
                    Ok::<_, Diagnostic>((body, quote(&c.sig, ctx.depth(), &cod), level))
                })?;
                let Some(cod_level) = cod_level else {
                    return Err(self.error(Code::TypeAnnotationRequired, raw.span, "cannot infer the sort of this lambda's result"));
                };
                let ty = Val::Pi(Rc::new(BindingVal {
                    name: name.clone(),
                    dom: dom_val,
                    cod: Closure::Term(ctx.env.clone(), Rc::new(cod)),
                    dom_level,
                    cod_level,
                }));
                Ok((Term::Lam(name.clone(), Some(Rc::new(dom)), Rc::new(body)), ty))
            }
            RawKind::Lam(name, None, _) => Err(self.error(
                Code::TypeAnnotationRequired,
                raw.span,
                format!("cannot infer the type of `{name}`; annotate it as `\\({name}: T) => ...`"),
            )),
            // Rule [App]
            RawKind::App(f, a) => {
                let (f_term, f_ty) = self.infer(ctx, f)?;
                let Val::Pi(pi) = f_ty.force(&self.sig) else {
                    return Err(self.error(
                        Code::TypeMismatch,
                        f.span,
                        format!("applied a value of type `{}`, which is not a function", self.show(ctx, &f_ty)),
                    ));
                };
                let a_term = self.check(ctx, a, &pi.dom)?;
                let ty = pi.cod.apply(&self.sig, self.eval(ctx, &a_term));
                Ok((Term::app(f_term, a_term), ty))
            }
            RawKind::Let(name, ann, val, body) => {
                let (ty, val) = self.let_binding(ctx, ann.as_deref(), val)?;
                let (ty_val, val_val) = (self.eval(ctx, &ty), self.eval(ctx, &val));
                let env = ctx.env.clone();
                ctx.define(name.clone(), ty_val, val_val);
                let body = self.infer(ctx, body);
                ctx.names.pop();
                ctx.types.pop();
                ctx.env = env;
                let (body, body_ty) = body?;
                Ok((Term::Let(name.clone(), Rc::new(ty), Rc::new(val), Rc::new(body)), body_ty))
            }
            RawKind::Ann(e, ty) => {
                let (ty, _) = self.check_type(ctx, ty)?;
                let ty_val = self.eval(ctx, &ty);
                let e = self.check(ctx, e, &ty_val)?;
                Ok((Term::Ann(Rc::new(e), Rc::new(ty)), ty_val))
            }
            RawKind::Prim(prim, args) => self.infer_primitive(ctx, *prim, args),
            // Rule [Eq-Form]
            RawKind::Eq(a, b) => {
                let (a, ty) = self.infer(ctx, a)?;
                let level = self.sort_of(ctx, &ty, raw.span)?;
                self.relevant(ctx, &ty, &level, raw.span)?;
                let b = self.check(ctx, b, &ty)?;
                let ty = quote(&self.sig, ctx.depth(), &ty);
                Ok((Term::Eq(level, Rc::new(ty), Rc::new(a), Rc::new(b)), Val::Sort(Level::Zero)))
            }
        }
    }

    /// The sort of a type a term was inferred to have.
    fn sort_of(&self, ctx: &mut Context, ty: &Val, span: Span) -> Result<Level> {
        match self.conversion(ctx).sort_of(ty) {
            Some(level) => Ok(level),
            None => Err(self.error(
                Code::TypeAnnotationRequired,
                span,
                format!("cannot tell which universe `{}` lives in", self.show(ctx, ty)),
            )),
        }
    }

    /// Equality is formed only at a type that is not a proposition: two
    /// proofs are already equal by conversion.
    /// See Note [Equality is not formed at a proposition].
    fn relevant(&self, ctx: &mut Context, ty: &Val, level: &Level, span: Span) -> Result<()> {
        if !level.is_zero() {
            return Ok(());
        }
        Err(self.error(
            Code::TypeMismatch,
            span,
            format!("equality is not formed at the proposition `{}`", self.show(ctx, ty)),
        ))
    }

    /// The domain and codomain of a Pi or Sigma type.
    fn binding(&self, ctx: &mut Context, name: &Name, dom: &Raw, cod: &Raw) -> Result<Binding> {
        let (dom, dom_level) = self.check_type(ctx, dom)?;
        let dom_val = self.eval(ctx, &dom);
        let (cod, cod_level) = self.under(ctx, name, dom_val, |c, ctx| c.check_type(ctx, cod))?;
        Ok(Binding {
            name: name.clone(),
            dom: Rc::new(dom),
            cod: Rc::new(cod),
            dom_level,
            cod_level,
        })
    }

    fn infer_primitive(&self, ctx: &mut Context, prim: Primitive, args: &[Raw]) -> Result<(Term, Val)> {
        let proposition = Val::Sort(Level::Zero);
        Ok(match prim {
            // Rule [Top]
            Primitive::Top => (Term::Top, proposition),
            Primitive::Tt => (Term::Tt, Val::Top),
            // Rule [Bottom]
            Primitive::Bottom => (Term::Bottom, proposition),
            Primitive::Absurd => {
                let (ty, _) = self.check_type(ctx, &args[0])?;
                let proof = self.check(ctx, &args[1], &Val::Bottom)?;
                let ty_val = self.eval(ctx, &ty);
                (Term::Absurd(Rc::new(ty), Rc::new(proof)), ty_val)
            }
            // Rule [Eq-Form]
            Primitive::Eq => {
                let (ty, level) = self.check_type(ctx, &args[0])?;
                let ty_val = self.eval(ctx, &ty);
                self.relevant(ctx, &ty_val, &level, args[0].span)?;
                let a = self.check(ctx, &args[1], &ty_val)?;
                let b = self.check(ctx, &args[2], &ty_val)?;
                (Term::Eq(level, Rc::new(ty), Rc::new(a), Rc::new(b)), proposition)
            }
            // Rule [Refl]
            Primitive::Refl => {
                let (a, ty) = self.infer(ctx, &args[0])?;
                let level = self.sort_of(ctx, &ty, args[0].span)?;
                self.relevant(ctx, &ty, &level, args[0].span)?;
                let a_val = self.eval(ctx, &a);
                (Term::Refl(Rc::new(a)), eq(&self.sig, level, ty, a_val.clone(), a_val))
            }
            // Rule [Transport]
            Primitive::Transp => {
                let (t, ty) = self.infer(ctx, &args[0])?;
                let level = self.sort_of(ctx, &ty, args[0].span)?;
                self.relevant(ctx, &ty, &level, args[0].span)?;
                let motive_ty = Val::Pi(Rc::new(BindingVal {
                    name: "_".into(),
                    dom: ty.clone(),
                    cod: Closure::Native(Rc::new(|_, _| Val::Sort(Level::Zero))),
                    dom_level: level.clone(),
                    cod_level: Level::constant(1),
                }));
                let motive = self.check(ctx, &args[1], &motive_ty)?;
                let motive_val = self.eval(ctx, &motive);
                let t_val = self.eval(ctx, &t);
                let proof = self.check(ctx, &args[2], &apply(&self.sig, motive_val.clone(), t_val.clone()))?;
                let t2 = self.check(ctx, &args[3], &ty)?;
                let t2_val = self.eval(ctx, &t2);
                let e = self.check(ctx, &args[4], &eq(&self.sig, level, ty, t_val, t2_val.clone()))?;
                let term = Term::Transp(Rc::new([t, motive, proof, t2, e].map(Rc::new)));
                (term, apply(&self.sig, motive_val, t2_val))
            }
            // Rule [Cast]
            Primitive::Cast => {
                let (from, level) = self.check_type(ctx, &args[0])?;
                let universe = Val::Sort(level.clone());
                let to = self.check(ctx, &args[1], &universe)?;
                let (from_val, to_val) = (self.eval(ctx, &from), self.eval(ctx, &to));
                let along = eq(&self.sig, level.succ(), universe, from_val.clone(), to_val.clone());
                let proof = self.check(ctx, &args[2], &along)?;
                let value = self.check(ctx, &args[3], &from_val)?;
                let term = Term::Cast(Rc::new(from), Rc::new(to), Rc::new(proof), Rc::new(value));
                (term, to_val)
            }
            Primitive::Quot => self.infer_quotient(ctx, args)?,
            Primitive::QIn => {
                return Err(self.error(
                    Code::TypeAnnotationRequired,
                    args[0].span,
                    "cannot infer which quotient this class belongs to; annotate it as `(@qin a : Q)`",
                ))
            }
            Primitive::QElim => self.infer_quotient_elim(ctx, args)?,
        })
    }

    // Rule [Quot-Form]
    fn infer_quotient(&self, ctx: &mut Context, args: &[Raw]) -> Result<(Term, Val)> {
        let (carrier, level) = self.check_type(ctx, &args[0])?;
        if !level.is_nonzero() {
            return Err(self.error(Code::Unsupported, args[0].span, "only data can be quotiented, not a proposition"));
        }
        let a = self.eval(ctx, &carrier);
        let relation = self.check(ctx, &args[1], &relation_type(a.clone(), level.clone()))?;
        let r = self.eval(ctx, &relation);
        let [reflexive, symmetric, transitive] = equivalence_laws(&a, &r, &level);
        let proofs = [
            self.check(ctx, &args[2], &reflexive)?,
            self.check(ctx, &args[3], &symmetric)?,
            self.check(ctx, &args[4], &transitive)?,
        ];

        let term = Term::Quot(Rc::new(carrier), Rc::new(relation), level.clone(), Rc::new(proofs.map(Rc::new)));
        Ok((term, Val::Sort(level)))
    }

    // Rule [Quot-Elim]
    fn infer_quotient_elim(&self, ctx: &mut Context, args: &[Raw]) -> Result<(Term, Val)> {
        let (q, q_ty) = self.infer(ctx, &args[3])?;
        let Val::Quot(quot) = q_ty.force(&self.sig) else {
            return Err(self.error(
                Code::TypeMismatch,
                args[3].span,
                format!("eliminated a value of type `{}`, which is not a quotient", self.show(ctx, &q_ty)),
            ));
        };
        let (motive, level) = self.infer_motive(ctx, &args[0], &q_ty, &quot.level)?;
        let p = self.eval(ctx, &motive);

        // (x: A) -> P (@qin x)
        let p1 = p.clone();
        let method_ty = native_pi("x", quot.carrier.clone(), quot.level.clone(), level.clone(), move |sig, x| {
            apply(sig, p1.clone(), Val::QIn(Rc::new(x)))
        });
        let method = self.check(ctx, &args[1], &method_ty)?;
        let f = self.eval(ctx, &method);

        // (x y: A) -> R x y -> @cast (P (@qin x)) (P (@qin y)) _ (f x) ~ f y
        let respects = respect_type(quot.clone(), p.clone(), f.clone(), level.clone());
        let respect = self.check(ctx, &args[2], &respects)?;

        let ty = apply(&self.sig, p, self.eval(ctx, &q));
        Ok((Term::QElim(Rc::new(motive), Rc::new(method), Rc::new(respect), level, Rc::new(q)), ty))
    }

    /// A motive `P : dom -> @Type m`, with its sort `m`. A lambda is checked
    /// against the domain and its body's sort read off; anything else must
    /// have a Pi type over `dom`.
    fn infer_motive(&self, ctx: &mut Context, raw: &Raw, dom: &Val, dom_level: &Level) -> Result<(Term, Level)> {
        if let RawKind::Lam(name, ann, body) = &raw.kind {
            let written = match ann {
                Some(ann) => {
                    let (t, _) = self.check_type(ctx, ann)?;
                    let given = self.eval(ctx, &t);
                    if !self.conversion(ctx).conv_type(&given, dom) {
                        return Err(self.mismatch(ctx, ann.span, dom, &given));
                    }
                    Some(Rc::new(t))
                }
                None => None,
            };
            let (body, level) = self.under(ctx, name, dom.clone(), |c, ctx| c.check_type(ctx, body))?;
            return Ok((Term::Lam(name.clone(), written, Rc::new(body)), level));
        }
        let (t, ty) = self.infer(ctx, raw)?;
        if let Val::Pi(pi) = ty.force(&self.sig) {
            let cod = pi.cod.apply(&self.sig, Val::var(ctx.depth()));
            if let Val::Sort(level) = cod.force(&self.sig).clone() {
                if self.conversion(ctx).conv_type(&pi.dom, dom) {
                    return Ok((t, level));
                }
            }
        }
        let expected = native_pi("_", dom.clone(), dom_level.clone(), Level::constant(1), |_, _| Val::Sort(Level::Zero));
        Err(self.error(
            Code::TypeMismatch,
            raw.span,
            format!("expected a motive over `{}`, found `{}`", self.show(ctx, dom), self.show(ctx, &ty)),
        )
        .with_note(format!("a motive has a type like `{}`", self.show(ctx, &expected))))
    }

    /// The type and value of `let x: ann = val`.
    fn let_binding(&self, ctx: &mut Context, ann: Option<&Raw>, val: &Raw) -> Result<(Term, Term)> {
        match ann {
            Some(ann) => {
                let (ty, _) = self.check_type(ctx, ann)?;
                let ty_val = self.eval(ctx, &ty);
                Ok((ty, self.check(ctx, val, &ty_val)?))
            }
            None => {
                let (val, ty) = self.infer(ctx, val)?;
                Ok((quote(&self.sig, ctx.depth(), &ty), val))
            }
        }
    }

    /// `D.Tag.{ fields }` as the application it stands for: the global
    /// `D.Tag` applied to `_` for each uniform parameter of `D`, which the
    /// spine infers, then to the fields in order. `.Tag` names the one
    /// constructor so tagged.
    fn constructor_spine(&self, raw: &Raw) -> Result<Raw> {
        let RawKind::Ctor { data, tag, fields } = &raw.kind else { unreachable!("a constructor") };
        let is_ctor = |id: &GlobalId| matches!(self.sig.global(*id).kind, GlobalKind::Constructor(..));
        let id = match data {
            Some(d) => self.sig.lookup(&format!("{d}.{tag}")).filter(is_ctor).ok_or_else(|| {
                self.error(Code::UnknownSymbol, raw.span, format!("`{d}` has no constructor `{tag}`"))
            })?,
            None => {
                let suffix = format!(".{tag}");
                let mut found: Vec<GlobalId> = (0..self.sig.len() as GlobalId)
                    .filter(|id| is_ctor(id) && self.sig.global(*id).name.ends_with(&suffix))
                    .collect();
                // The script's own constructors come before the prelude's.
                if found.iter().any(|id| !self.sig.is_prelude(*id)) {
                    found.retain(|id| !self.sig.is_prelude(*id));
                }
                match found.as_slice() {
                    [id] => *id,
                    [] => return Err(self.error(Code::UnknownSymbol, raw.span, format!("no constructor is tagged `{tag}`"))),
                    [a, b, ..] => {
                        return Err(self.error(
                            Code::AmbiguousName,
                            raw.span,
                            format!("`.{tag}` names both `{}` and `{}`; write the type, as in `{}`", self.sig.global(*a).name, self.sig.global(*b).name, self.sig.global(*a).name),
                        ))
                    }
                }
            }
        };
        let GlobalKind::Constructor(data_id, index) = self.sig.global(id).kind else { unreachable!("a constructor") };
        let decl = self.sig.data(data_id);
        let surface = &decl.constructors[index].surface;
        let name = &self.sig.global(id).name;
        if fields.len() != surface.len() {
            return Err(self.error(
                Code::TypeMismatch,
                raw.span,
                format!("`{name}` has {} field(s), given {}", surface.len(), fields.len()),
            ));
        }
        let mut ordered: Vec<Option<&Raw>> = vec![None; surface.len()];
        for (i, (field, value)) in fields.iter().enumerate() {
            let at = match field {
                None => i,
                Some(f) => surface.iter().position(|p| p.name == *f).ok_or_else(|| {
                    self.error(Code::UnknownSymbol, value.span, format!("`{name}` has no field `{f}`"))
                })?,
            };
            if ordered[at].replace(value).is_some() {
                return Err(self.error(Code::DuplicateSymbol, value.span, format!("field `{}` of `{name}` is given twice", surface[at].name)));
            }
        }
        let span = raw.span;
        let head = Raw { kind: RawKind::Var(name.clone(), Vec::new()), span };
        let holes = (0..decl.uniform).map(|_| Raw { kind: RawKind::Hole, span });
        let args = holes.chain(ordered.into_iter().map(|f| f.expect("every field is given").clone()));
        Ok(args.fold(head, |f, a| Raw { kind: RawKind::App(Box::new(f), Box::new(a)), span }))
    }

    fn infer_var(&self, ctx: &mut Context, span: Span, name: &Name, level_args: &[LevelArg]) -> Result<(Term, Val)> {
        if let Some(level) = ctx.names.iter().rposition(|n| n == name) {
            if let Some(arg) = level_args.first() {
                return Err(self.error(Code::TypeMismatch, arg.span, format!("`{name}` is a local variable and takes no levels")));
            }
            let ix = ctx.depth() - 1 - level as Lvl;
            return Ok((Term::Var(ix), ctx.types[level].clone()));
        }
        let Some(id) = self.sig.lookup(name) else {
            let locals = ctx.names.iter().map(|n| &**n);
            let mut err = self.error(Code::UnknownSymbol, span, format!("unknown name `{name}`"));
            if !self.suggest {
                return Err(err);
            }
            if let Some(near) = closest(name, locals.chain(self.sig.visible_names())) {
                err = err.with_help(format!("did you mean `{near}`?"));
            }
            return Err(err);
        };
        // A global with a level left out is an open spine, which infers it.
        let levels = self.level_args(ctx, name, id, level_args)?;
        // Rule [Level-Polymorphism]
        let levels: Rc<[Level]> = levels.into_iter().map(|l| l.expect("every level is given")).collect();
        let ty = global_type(&self.sig, id, levels.clone());
        Ok((Term::Global(id, levels), ty))
    }

    /// `e.f`: the global `D.f` at `D`'s levels, applied to the parameters
    /// of `e`'s type `D ps` and to `e`.
    fn infer_field(&self, ctx: &mut Context, e: &Raw, field: &Name, span: Span) -> Result<(Term, Val)> {
        let (record, ty) = self.infer(ctx, e)?;
        let Val::Data(data) = ty.force(&self.sig).clone() else {
            return Err(self.error(
                Code::TypeMismatch,
                e.span,
                format!("field `{field}` of a value of type `{}`, which is not a struct", self.show(ctx, &ty)),
            ));
        };
        let decl = self.sig.data(data.data);
        let name = &self.sig.global(decl.global).name;
        let Some(id) = self.sig.lookup(&format!("{name}.{field}")) else {
            return Err(self.error(Code::Unsupported, span, format!("`{name}` has no projection `{field}`")));
        };
        let mut term = Term::Global(id, data.levels.clone());
        let mut f_ty = global_type(&self.sig, id, data.levels.clone());
        for p in &data.params {
            let Val::Pi(pi) = f_ty.force(&self.sig) else { unreachable!("a projection takes its type's parameters") };
            term = Term::app(term, quote(&self.sig, ctx.depth(), p));
            f_ty = pi.cod.apply(&self.sig, p.clone());
        }
        let Val::Pi(pi) = f_ty.force(&self.sig) else { unreachable!("a projection takes the value it projects") };
        let ty = pi.cod.apply(&self.sig, self.eval(ctx, &record));
        Ok((Term::app(term, record), ty))
    }

    /// The levels `&{.u = l}` gives global `id`, by parameter, `None`
    /// where left out.
    fn level_args(&self, ctx: &Context, name: &str, id: GlobalId, level_args: &[LevelArg]) -> Result<Vec<Option<Level>>> {
        let params = &self.sig.global(id).level_params;
        let mut levels: Vec<Option<Level>> = vec![None; params.len()];
        for arg in level_args {
            let Some(i) = params.iter().position(|p| *p == arg.name) else {
                return Err(self.error(Code::UnknownSymbol, arg.span, format!("`{name}` has no level `{}`", arg.name)));
            };
            if levels[i].is_some() {
                return Err(self.error(Code::DuplicateSymbol, arg.span, format!("level `{}` is given twice", arg.name)));
            }
            levels[i] = Some(self.level(ctx, &arg.level)?);
        }
        Ok(levels)
    }

    fn level(&self, ctx: &Context, raw: &RawLevel) -> Result<Level> {
        Ok(match raw {
            RawLevel::Num(n) => Level::constant(*n),
            RawLevel::Name(name, span) => match ctx.level_names.iter().position(|n| n == name) {
                Some(i) => Level::Param(i as u32),
                None => {
                    let mut err = self.error(Code::UnknownSymbol, *span, format!("unknown level `{name}`"));
                    if let Some(near) = closest(name, ctx.level_names.iter().map(|n| &**n)) {
                        err = err.with_help(format!("did you mean `{near}`?"));
                    }
                    return Err(err);
                }
            },
            RawLevel::Plus(l, n) => (0..*n).fold(self.level(ctx, l)?, |l, _| l.succ()),
            RawLevel::Max(a, b) => Level::max(&self.level(ctx, a)?, &self.level(ctx, b)?),
            RawLevel::IMax(a, b) => Level::imax(&self.level(ctx, a)?, &self.level(ctx, b)?),
        })
    }
}

// Note [Booleans as propositions]
//
// A boolean where a type is expected is the proposition `b ~ true`, as in
// SSReflect, where `is_true b` is the coercion from `bool` to `Prop`, and as
// the frontend reads it (#539). The checker writes the equality out, so the
// elaborated term is an ordinary `Eq` at the prelude's `Bool` and the
// re-check and the computation rules never see a boolean in a type: the rule
// is notation over Eq-Form. A comparison computes by the recursors of the
// prelude's `@Nat`, so `3 < 10` is `true ~ true`, which is `@Top`, and
// `30 < 10` is `false ~ true`, which is `@Bottom`. With a variable,
// `n < 10 ~ true` is stuck until `n` is known, and a proof of it is a
// hypothesis, or an induction over `n` (See Rule [Data-Elim]).
// Only the prelude's `Bool` is read so: a script's own boolean type is
// data, not notation.

// Note [Operators resolve by their operands]
//
// The kernel has no interfaces, so `a + b` is a global applied to `a` and
// `b`, chosen by name. The prelude has `+`, `-`, `*` and the comparisons on
// `@Nat` under the operator's own name and on `@Int` as `@Int.+` and so on;
// the frontend picks between such instances by the operands' type, and so
// does the checker: it infers the first operand that is not numerals under
// arithmetic (`2 - 7`) and takes the `@Int` global when that operand is an
// `@Int`, the `@Nat` one otherwise. With numerals alone, `2 + 3` is an
// `@Int` where one is expected or where a numeral is negated (`-2 + 3`),
// and a `@Nat` anywhere else. The other operands are then checked
// against the global's type, so a numeral among them is an `@Int` if the
// global is. A script that defines the operator itself gets its own global,
// whatever the operands, and an operator the prelude has for one type only
// (`&&`, `not`, `-a`) is that global. Either way the result is an ordinary
// application, so the choice adds no rule.

// Note [Equality is not formed at a proposition]
//
// TT^obs and CC^obs form `t ~ u` only at a type in a relevant universe (PT22
// and PT23 Fig. 2, Eq-Form), and so do `@refl` and `@transp`: two proofs are
// equal by conversion, so the equality would say nothing. A type whose
// universe is a level parameter that may be `0` is allowed, and its equality
// stays stuck until the level is known. Equality still meets proofs inside
// data, as the second component of a pair or a field of a constructor; there
// it is `{}`, as for a Box type.
// See Rule [Eq-Box].

mod matches;
mod spine;

#[cfg(test)]
pub(crate) mod tests;
