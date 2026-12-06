//! Inductive types: the types of their constructors and recursor, and the
//! recursor's computation rule.
//!
//! An inductive declaration `D (params) (indices) : @Type l` lists
//! constructors whose fields may mention the parameters, earlier fields, and
//! `D params ys` itself as the result of a field's type,
//! `(a: A) -> D params ys` (strict positivity without nested occurrences).
//! A constructor of an indexed family states its result, `Tag: {fields} -> D params ys`.
//! Indexed families are not primitive: they are stored forded.
//! See Note [Indexed families are forded].
//!
//! The recursor follows Dybjer's schema ("Inductive families", FAC 1994), in
//! Lean's argument order:
//!
//! ```text
//! D.elim : &{..., m: @l} -> (params) -> (motive: D params -> @Type m)
//!        -> (method for each constructor) -> (x: D params) -> motive x
//! ```
//!
//! where the method for `Tag: {f1: A1, ..., fn: An}` takes the fields, then
//! one induction hypothesis for each recursive field, and returns
//! `motive D.Tag.{ f1, ..., fn }`. The hypothesis for `fi: (a: B) -> D params ys`
//! is `(a: B) -> motive ys (fi a)`, which for a whole field is `motive ys fi`. Iota
//! reduction applies the method of a constructor value to its fields and to
//! the recursor's results on the recursive ones.
//!
//! Input: a checked [`DataDecl`]. Output: core types for its globals, and
//! values for their applications.
//!
//! Entry points: [`constructor_type`], [`recursor_type`], [`recursor_value`].

use std::rc::Rc;

use crate::level::Level;
use crate::nbe::{apply, eval, Closure, Env, Neutral, Val};
use crate::observational::cast;
use crate::signature::{ConstructorDecl, DataDecl, DataId, GlobalKind, Param, Signature};
use crate::term::{rename, shift, Binding, Index, Name, Term};

// ## Types of the generated globals

/// The variable bound at de Bruijn level `level`, seen from `depth`.
fn var(depth: u32, level: u32) -> Term {
    assert!(level < depth, "variable level {level} escapes depth {depth}");
    Term::Var(depth - 1 - level)
}

fn pi(name: &Name, dom: Term, dom_level: Level, cod: Term, cod_level: Level) -> Term {
    Term::Pi(Rc::new(Binding {
        name: name.clone(),
        dom: Rc::new(dom),
        cod: Rc::new(cod),
        dom_level,
        cod_level,
    }))
}

/// Wrap `body` (of sort `level`) in Pi binders for `params`, innermost last.
fn pis(params: &[(Name, Term, Level)], body: Term, level: Level) -> (Term, Level) {
    params.iter().rev().fold((body, level), |(body, level), (name, ty, dom_level)| {
        let sort = Level::imax(dom_level, &level);
        (pi(name, ty.clone(), dom_level.clone(), body, level), sort)
    })
}

/// The levels a declaration's globals refer to themselves at: its parameters.
fn own_levels(count: usize) -> Rc<[Level]> {
    (0..count as u32).map(Level::Param).collect()
}

fn apply_all(head: Term, args: impl IntoIterator<Item = Term>) -> Term {
    args.into_iter().fold(head, Term::app)
}

fn telescope(params: &[Param]) -> Vec<(Name, Term, Level)> {
    params.iter().map(|p| (p.name.clone(), (*p.ty).clone(), p.level.clone())).collect()
}

/// `D params`, with the parameters at levels `first..first + params`.
fn data_applied_from(decl: &DataDecl, levels: usize, depth: u32, first: u32) -> Term {
    let params = (0..decl.params.len() as u32).map(|p| var(depth, first + p));
    apply_all(Term::Global(decl.global, own_levels(levels)), params)
}

// Rule [Data-Ctor]
/// `(params) -> (fields) -> D params indices`, over the uniform parameters
/// and the fields as written.
// Rule [Data-Ford]
// See Note [Indexed families are forded].
/// A constructor's forded fields, over all of `decl.params`: the `surface`
/// fields (over the uniform parameters), then one equality `y_i ~ x_i` per
/// index, where `y_i` is the index the constructor states and `x_i` the
/// index parameter. `recursive` marks the surface fields that are `D`
/// itself; the equalities are not.
pub fn ford(decl: &DataDecl, surface: &[Param], recursive: Vec<Option<usize>>, indices: &[Rc<Term>]) -> (Vec<Param>, Vec<Option<usize>>) {
    let (np, u) = (decl.params.len(), decl.uniform);
    let (ni, nf) = ((np - u) as u32, surface.len() as u32);
    let mut fields: Vec<Param> = surface
        .iter()
        .enumerate()
        .map(|(f, p)| Param { name: p.name.clone(), ty: Rc::new(shift(&p.ty, f as u32, ni)), level: p.level.clone() })
        .collect();
    let mut recursive = recursive;
    for (i, y) in indices.iter().enumerate() {
        let i32_ = i as u32;
        let index = &decl.params[u + i];
        let depth = np as u32 + nf + i32_;
        let y = rename(y, 0, &|v| if v < nf { v + i32_ } else { v + i32_ + ni });
        let x = Term::Var(depth - 1 - (u as u32 + i32_));
        let ty = shift(&index.ty, 0, ni + nf);
        fields.push(Param {
            name: format!("{}_eq", index.name).into(),
            ty: Rc::new(Term::Eq(index.level.clone(), Rc::new(ty), Rc::new(y), Rc::new(x))),
            level: Level::Zero,
        });
        recursive.push(None);
    }
    (fields, recursive)
}

pub fn constructor_type(decl: &DataDecl, levels: usize, index: usize) -> Term {
    let ctor = &decl.constructors[index];
    let u = decl.uniform as u32;
    let depth = u + ctor.surface.len() as u32;
    let params = (0..u).map(|p| var(depth, p));
    let indices = ctor.indices.iter().map(|y| (**y).clone());
    let result = apply_all(Term::Global(decl.global, own_levels(levels)), params.chain(indices));
    let (fields, sort) = pis(&telescope(&ctor.surface), result, decl.level.clone());
    pis(&telescope(&decl.params[..decl.uniform]), fields, sort).0
}

/// A field's type `(a_1: A_1) -> ... -> (a_k: A_k) -> body`, as its leading
/// Pi binders and the rest. A recursive field's `body` is `D params ys`.
pub fn recursive_shape(ty: &Term) -> (Vec<&Binding>, &Term) {
    let mut binders = Vec::new();
    let mut t = ty;
    while let Term::Pi(b) = t {
        binders.push(&**b);
        t = &b.cod;
    }
    (binders, t)
}

/// The arguments after the uniform parameters in the type of recursive
/// field `field`: the indices it is at, under its Pi binders.
fn recursive_indices(uniform: usize, ctor: &ConstructorDecl, field: usize) -> Vec<Term> {
    let mut args = Vec::new();
    let mut t = recursive_shape(&ctor.surface[field].ty).1;
    while let Term::App(f, a) = t {
        args.push((**a).clone());
        t = f;
    }
    args.reverse();
    args.split_off(uniform)
}

/// Move `t`, a term over the uniform parameters and the first `fields`
/// fields, to depth `depth`, where the fields start at level `base`. The
/// `under` innermost variables are binders inside `t`'s context, and stay.
fn relocate(t: &Term, uniform: u32, fields: u32, base: u32, depth: u32, under: u32) -> Term {
    rename(t, under, &|v| {
        let level = if v < fields { base + fields - 1 - v } else { uniform - 1 - (v - fields) };
        depth - 1 - level
    })
}

// Rule [Data-Eq-Projection]
/// The projection out of `D a ~ D a'` for field `field` of constructor
/// `index`: the equality of that field's types, over the earlier fields at
/// `a` and their casts to `a'`.
/// See Note [Equality of two instances of one inductive type is stuck].
///
/// ```text
/// (a: params) -> (a': params) -> D a ~ D a' -> (b_0: B_0[a]) -> ...
///   -> B_j[a, b] ~ (let b'_0: B_0[a'] = @cast B_0[a] B_0[a'] _ b_0 in ... in B_j[a', b'])
/// ```
pub fn projection_type(decl: &DataDecl, levels: usize, index: usize, field: usize) -> Term {
    let ctor = &decl.constructors[index];
    let np = decl.params.len() as u32;
    let j = field as u32;
    let fields = &ctor.fields;

    // `B_k[a, b_<k]` right under the binders `b_<k`, where its parameters
    // skip `e` and `a'`; then moved out by `extra` binders.
    let at_a = |k: usize, extra: u32| shift(&shift(&fields[k].ty, k as Index, np + 1), 0, extra);
    // `B_k[a', b'_<k]` under the `k` lets that bind `b'_<k`, where its
    // parameters skip the `b`s and `e`.
    let at_a2 = |k: usize| shift(&fields[k].ty, k as Index, j + 1);

    let mut primed = at_a2(field);
    for k in (0..field).rev() {
        // Under `k` lets, field `b_t` of the outer binders is `j` further
        // out than right under them, and `b_k` itself is at `j - 1`.
        let from = at_a(k, j);
        let value = Term::Var(j - 1);
        let moved = Term::Cast(Rc::new(from), Rc::new(at_a2(k)), Rc::new(Term::Irrelevant), Rc::new(value));
        primed = Term::Let(format!("{}'", fields[k].name).into(), Rc::new(at_a2(k)), Rc::new(moved), Rc::new(primed));
    }
    let level = fields[field].level.clone();
    let goal = Term::Eq(level.succ(), Rc::new(Term::Sort(level)), Rc::new(at_a(field, 0)), Rc::new(primed));

    let earlier: Vec<(Name, Term, Level)> =
        (0..field).map(|k| (fields[k].name.clone(), at_a(k, 0), fields[k].level.clone())).collect();
    let (body, sort) = pis(&earlier, goal, Level::Zero);
    let depth = 2 * np;
    let same = Term::Eq(
        decl.level.succ(),
        Rc::new(Term::Sort(decl.level.clone())),
        Rc::new(data_applied_from(decl, levels, depth, 0)),
        Rc::new(data_applied_from(decl, levels, depth, np)),
    );
    let (body, sort) = pis(&[("e".into(), same, Level::Zero)], body, sort);
    let mut params = telescope(&decl.params);
    for p in telescope(&decl.params) {
        params.push((format!("{}'", p.0).into(), p.1, p.2));
    }
    pis(&params, body, sort).0
}

// Algorithm [Recursor generation]
// Rule [Data-Elim]
// Rule [Data-Mutual]
/// The recursor's type; `levels` counts the declaration's own level
/// parameters, and the motives' sorts are the parameters after them, one per
/// member of its block.
///
/// ```text
/// (params) -> (motive: (indices) -> D params indices -> @Type m) -> (methods)
///   -> (indices) -> (x: D params indices) -> motive indices x
/// ```
///
/// with a motive per member and the methods of every member's constructors
/// for a mutual block. See Note [Mutual inductive types].
pub fn recursor_type(sig: &Signature, data: DataId, levels: usize) -> Term {
    let decl = sig.data(data);
    let layout = sig.layout(data);
    let block: Vec<&DataDecl> = decl.block.iter().map(|d| sig.data(*d)).collect();
    let n = block.len() as u32;
    let u = decl.uniform as u32;
    let ni = (decl.params.len() - decl.uniform) as u32;
    let k = layout.methods as u32;
    let motive_level = |j: usize| Level::Param((levels + j) as u32);
    let m = motive_level(layout.position);
    // The major premise, named apart from the parameters and indices so the
    // type prints unambiguously.
    let mut x: Name = "x".into();
    while block.iter().any(|d| d.params.iter().any(|p| p.name == x)) {
        x = format!("{x}2").into();
    }
    let indices = &decl.params[decl.uniform..];

    // `(indices) -> (x: D params indices) -> motive indices x`, under the
    // parameters, the motives and the methods.
    let outside = n + k;
    let base = u + outside;
    let depth = base + ni + 1;
    let index_vars = |depth: u32| (0..ni).map(move |i| var(depth, base + i));
    let applied = Term::app(apply_all(var(depth, u + layout.position as u32), index_vars(depth)), Term::Var(0));
    let data_ty = apply_all(
        Term::Global(decl.global, own_levels(levels)),
        (0..u).map(|p| var(depth - 1, p)).chain(index_vars(depth - 1)),
    );
    let mut rest = (pi(&x, data_ty, decl.level.clone(), applied, m.clone()), Level::imax(&decl.level, &m));
    for (i, index) in indices.iter().enumerate().rev() {
        let ty = shift(&index.ty, i as Index, outside);
        let sort = Level::imax(&index.level, &rest.1);
        rest = (pi(&index.name, ty, index.level.clone(), rest.0, rest.1), sort);
    }

    let mut methods: Vec<(Name, Term, Level)> = Vec::new();
    for (j, member) in block.iter().enumerate() {
        for c in 0..member.constructors.len() {
            let (ty, level) = method_type(&block, j, c, methods.len(), levels);
            let tag = &member.constructors[c].name;
            let name: Name = match n {
                1 => format!("case_{tag}").into(),
                _ => format!("case_{}.{tag}", sig.global(member.global).name).into(),
            };
            methods.push((name, ty, level));
        }
    }
    for (name, method, method_level) in methods.into_iter().rev() {
        let sort = Level::imax(&method_level, &rest.1);
        rest = (pi(&name, method, method_level, rest.0, rest.1), sort);
    }

    // `(P: (indices) -> D params indices -> @Type m) -> ...`, one per member.
    for (j, member) in block.iter().enumerate().rev() {
        let j32 = j as u32;
        let mj = motive_level(j);
        let own: Vec<(Name, Term, Level)> = member.params[member.uniform..]
            .iter()
            .enumerate()
            .map(|(i, p)| (p.name.clone(), shift(&p.ty, i as Index, j32), p.level.clone()))
            .collect();
        let nij = own.len() as u32;
        let at = u + j32 + nij;
        let args = (0..u).map(|p| var(at, p)).chain((0..nij).map(|i| var(at, u + j32 + i)));
        let member_ty = apply_all(Term::Global(member.global, own_levels(levels)), args);
        let motive_target = pi(&x, member_ty, member.level.clone(), Term::Sort(mj.clone()), mj.succ());
        let (motive_ty, motive_level) = pis(&own, motive_target, Level::imax(&member.level, &mj.succ()));
        let name: Name = match n {
            1 => "motive".into(),
            _ => format!("motive_{}", sig.global(member.global).name).into(),
        };
        let sort = Level::imax(&motive_level, &rest.1);
        rest = (pi(&name, motive_ty, motive_level, rest.0, rest.1), sort);
    }
    pis(&telescope(&decl.params[..decl.uniform]), rest.0, rest.1).0
}

/// The method for constructor `index` of member `member` of `block`, the
/// `method`th of all, in the context of the parameters, the motives and the
/// methods before it:
/// `(fields) -> (motive ys f for each recursive field f: D params ys) -> motive indices D.Tag.{ fields }`,
/// where each hypothesis is at the motive of the member its field is.
fn method_type(block: &[&DataDecl], member: usize, index: usize, method: usize, levels: usize) -> (Term, Level) {
    let decl = block[member];
    let ctor = &decl.constructors[index];
    let u = decl.uniform as u32;
    let outside = (block.len() + method) as u32;
    let base = u + outside;
    let motive_level = |j: usize| Level::Param((levels + j) as u32);
    let mut binders: Vec<(Name, Term, Level)> = Vec::new();
    for (f, field) in ctor.surface.iter().enumerate() {
        // A field's type was checked over the parameters and earlier fields;
        // here the motives and earlier methods sit between them.
        binders.push((field.name.clone(), shift(&field.ty, f as Index, outside), field.level.clone()));
    }
    let nf = ctor.surface.len() as u32;
    for (f, p) in ctor.recursive.iter().take(ctor.surface.len()).enumerate().filter_map(|(f, r)| r.map(|p| (f, p))) {
        // `(a: A) -> P ys (f a)`, under the field's own Pi binders `a`.
        let depth = base + binders.len() as u32;
        let branches = recursive_shape(&ctor.surface[f].ty).0;
        let k = branches.len() as u32;
        let doms: Vec<(Name, Term, Level)> = branches
            .iter()
            .enumerate()
            .map(|(i, b)| (b.name.clone(), relocate(&b.dom, u, f as u32, base, depth, i as u32), b.dom_level.clone()))
            .collect();
        let ys = recursive_indices(decl.uniform, ctor, f).into_iter().map(|y| relocate(&y, u, f as u32, base, depth, k));
        let branch = apply_all(var(depth + k, base + f as u32), (0..k).map(|i| Term::Var(k - 1 - i)));
        let (hypothesis, level) = pis(&doms, Term::app(apply_all(var(depth + k, u + p as u32), ys), branch), motive_level(p));
        binders.push((format!("ih_{}", ctor.surface[f].name).into(), hypothesis, level));
    }
    let depth = base + binders.len() as u32;
    let params = (0..u).map(|p| var(depth, p));
    let fields = (0..nf).map(|f| var(depth, base + f));
    let value = apply_all(Term::Global(ctor.global, own_levels(levels)), params.chain(fields));
    let ys = ctor.indices.iter().map(|y| relocate(y, u, nf, base, depth, 0));
    let result = Term::app(apply_all(var(depth, u + member as u32), ys), value);
    pis(&binders, result, motive_level(member))
}

// ## Values of the generated globals

/// A function of `names.len()` arguments that calls `done` once it has them
/// all, so a partly applied type former, constructor or recursor is an
/// ordinary lambda.
pub fn curry(names: Rc<[Name]>, collected: Vec<Val>, done: Rc<dyn Fn(&Signature, Vec<Val>) -> Val>, sig: &Signature) -> Val {
    if collected.len() == names.len() {
        return done(sig, collected);
    }
    let name = names[collected.len()].clone();
    Val::Lam(
        name,
        Closure::Native(Rc::new(move |sig, arg| {
            let mut collected = collected.clone();
            collected.push(arg);
            curry(names.clone(), collected, done.clone(), sig)
        })),
    )
}

/// An inductive type applied to its parameters.
pub struct DataVal {
    pub data: DataId,
    pub levels: Rc<[Level]>,
    pub params: Vec<Val>,
}

/// A constructor applied to the parameters and all its fields.
pub struct ConstructorVal {
    pub data: DataId,
    pub index: usize,
    pub levels: Rc<[Level]>,
    pub params: Vec<Val>,
    pub fields: Vec<Val>,
}

/// The recursor's arguments before the major premise: the parameters, the
/// motives and the methods, then the indices.
pub struct RecursorArgs {
    pub data: DataId,
    pub levels: Rc<[Level]>,
    pub args: Vec<Val>,
}

impl RecursorArgs {
    pub fn motive(&self, sig: &Signature) -> &Val {
        &self.args[sig.data(self.data).uniform + sig.layout(self.data).position]
    }

    /// The parameters, the motives and the methods, which every recursor
    /// of the block takes alike.
    fn shared<'a>(&'a self, sig: &Signature) -> &'a [Val] {
        let layout = sig.layout(self.data);
        &self.args[..sig.data(self.data).uniform + layout.members + layout.methods]
    }

    /// The method for constructor `index` of the declaration.
    fn method(&self, sig: &Signature, index: usize) -> &Val {
        let layout = sig.layout(self.data);
        &self.args[sig.data(self.data).uniform + layout.members + layout.first_method + index]
    }

    /// The indices the major premise is at.
    pub fn indices(&self, sig: &Signature) -> &[Val] {
        let layout = sig.layout(self.data);
        &self.args[sig.data(self.data).uniform + layout.members + layout.methods..]
    }

    /// `P indices major`, the type of the recursor's result.
    pub fn result_type(&self, sig: &Signature, major: Val) -> Val {
        let at = self.indices(sig).iter().fold(self.motive(sig).clone(), |f, i| apply(sig, f, i.clone()));
        apply(sig, at, major)
    }
}

pub fn data_value(sig: &Signature, data: DataId, levels: Rc<[Level]>) -> Val {
    let names: Rc<[Name]> = sig.data(data).params.iter().map(|p| p.name.clone()).collect();
    let done = Rc::new(move |_: &Signature, params: Vec<Val>| {
        Val::Data(Rc::new(DataVal {
            data,
            levels: levels.clone(),
            params,
        }))
    });
    curry(names, Vec::new(), done, sig)
}

pub fn constructor_value(sig: &Signature, data: DataId, index: usize, levels: Rc<[Level]>) -> Val {
    let decl = sig.data(data);
    let u = decl.uniform;
    let fields = decl.constructors[index].surface.iter();
    let names: Rc<[Name]> = decl.params[..u].iter().chain(fields).map(|p| p.name.clone()).collect();
    let done = Rc::new(move |sig: &Signature, mut args: Vec<Val>| {
        let fields = args.split_off(u);
        if let Some(n) = as_numeral(sig, data, index, &fields) {
            return Val::Nat(n);
        }
        Val::Constructor(Rc::new(canonical(sig, data, index, levels.clone(), args, fields)))
    });
    curry(names, Vec::new(), done, sig)
}

// Rule [Nat-Literal]
/// The numeral a constructor of the prelude's `@Nat` is, given its fields:
/// `@Nat.Zero` is `0`, and `@Nat.Succ` of numeral `n` is `n + 1`.
fn as_numeral(sig: &Signature, data: DataId, index: usize, fields: &[Val]) -> Option<u64> {
    let builtins = sig.builtins()?;
    let ctor = sig.data(data).constructors[index].global;
    if ctor == builtins.zero {
        return Some(0);
    }
    match fields {
        [Val::Nat(n)] if ctor == builtins.succ => n.checked_add(1),
        _ => None,
    }
}

// Rule [Nat-Literal]
/// Numeral `n` as the constructor it stands for: `@Nat.Zero`, or
/// `@Nat.Succ` of numeral `n - 1`.
pub fn numeral_constructor(sig: &Signature, n: u64) -> Rc<ConstructorVal> {
    let builtins = sig.builtins().expect("only a script, after the prelude, has a numeral");
    let (ctor, fields) = match n.checked_sub(1) {
        None => (builtins.zero, Vec::new()),
        Some(pred) => (builtins.succ, vec![Val::Nat(pred)]),
    };
    let GlobalKind::Constructor(data, index) = sig.global(ctor).kind else { unreachable!("`@Nat.Succ` is a constructor") };
    Rc::new(canonical(sig, data, index, Rc::new([]), Vec::new(), fields))
}

/// The number `v` is, when it is a numeral or `@Nat.Succ` over one, such as
/// `@Nat.Succ.{ @Nat.pred 5 }`.
pub fn numeral_value(sig: &Signature, v: &Val) -> Option<u64> {
    let builtins = sig.builtins()?;
    let mut succs = 0u64;
    let mut v = v.force(sig).clone();
    loop {
        match v {
            Val::Nat(n) => return n.checked_add(succs),
            Val::Constructor(c) if sig.data(c.data).constructors[c.index].global == builtins.succ => {
                succs = succs.checked_add(1)?;
                v = c.fields[0].force(sig).clone();
            }
            Val::Constructor(c) if sig.data(c.data).constructors[c.index].global == builtins.zero => return Some(succs),
            _ => return None,
        }
    }
}

/// `v`, with a numeral at its head expanded to its constructor.
pub fn expand_numeral(sig: &Signature, v: Val) -> Val {
    match v {
        Val::Nat(n) => Val::Constructor(numeral_constructor(sig, n)),
        v => v,
    }
}

/// Constructor `index` at the uniform parameters `params` and its written
/// `fields`, at the indices its result states: the forded value, with the
/// irrelevant witness for each index equality.
pub fn canonical(sig: &Signature, data: DataId, index: usize, levels: Rc<[Level]>, params: Vec<Val>, fields: Vec<Val>) -> ConstructorVal {
    let decl = sig.data(data);
    let ctor = &decl.constructors[index];
    let env = params.iter().chain(&fields).fold(Env::with_levels(levels.clone()), |env, v| env.extend(v.clone()));
    let mut all_params = params;
    all_params.extend(ctor.indices.iter().map(|y| eval(sig, &env, y)));
    let mut all_fields = fields;
    all_fields.extend(ctor.indices.iter().map(|_| Val::Irrelevant));
    ConstructorVal {
        data,
        index,
        levels,
        params: all_params,
        fields: all_fields,
    }
}

pub fn recursor_value(sig: &Signature, data: DataId, levels: Rc<[Level]>) -> Val {
    let decl = sig.data(data);
    let mut names: Vec<Name> = decl.params[..decl.uniform].iter().map(|p| p.name.clone()).collect();
    for member in decl.block.iter() {
        names.push(match decl.block.len() {
            1 => "motive".into(),
            _ => format!("motive_{}", sig.global(sig.data(*member).global).name).into(),
        });
    }
    for member in decl.block.iter() {
        names.extend(sig.data(*member).constructors.iter().map(|c| Name::from(format!("case_{}", c.name))));
    }
    names.extend(decl.params[decl.uniform..].iter().map(|p| p.name.clone()));
    names.push("x".into());
    let done = Rc::new(move |sig: &Signature, mut args: Vec<Val>| {
        let major = args.pop().expect("the recursor has a major premise");
        let rec = RecursorArgs {
            data,
            levels: levels.clone(),
            args,
        };
        iota(sig, Rc::new(rec), major)
    });
    curry(names.into(), Vec::new(), done, sig)
}

// Rule [Data-Iota]
/// The recursor applied to a major premise: the method of a constructor, or
/// stuck on a neutral. For an indexed family the method's result is at the
/// constructor's own indices, and is cast to the major premise's.
/// See Note [Indexed families are forded].
pub fn iota(sig: &Signature, rec: Rc<RecursorArgs>, major: Val) -> Val {
    match major.force(sig).clone() {
        Val::Constructor(c) => {
            assert_eq!(c.data, rec.data, "the recursor of one type met a constructor of another");
            let decl = sig.data(rec.data);
            let ctor = &decl.constructors[c.index];
            let (u, nf) = (decl.uniform, ctor.surface.len());
            let fields = &c.fields[..nf];
            let method = rec.method(sig, c.index).clone();
            let applied = fields.iter().fold(method, |f, a| apply(sig, f, a.clone()));
            let result = (0..nf)
                .filter_map(|f| ctor.recursive[f].map(|p| (f, p)))
                .fold(applied, |f, (r, p)| apply(sig, f, hypothesis(sig, &rec, &c, r, p)));
            if decl.uniform == decl.params.len() {
                return result;
            }
            // Rule [Data-Ford]
            let own = canonical(sig, c.data, c.index, c.levels.clone(), c.params[..u].to_vec(), fields.to_vec());
            let own_rec = RecursorArgs {
                data: rec.data,
                levels: rec.levels.clone(),
                args: rec.shared(sig).iter().cloned().chain(own.params[u..].iter().cloned()).collect(),
            };
            let from = own_rec.result_type(sig, Val::Constructor(Rc::new(own)));
            let to = rec.result_type(sig, Val::Constructor(c.clone()));
            cast(sig, from, to, Val::Irrelevant, result)
        }
        Val::Neutral(n) => Val::neutral(Neutral::Recursor(rec, n)),
        // Rule [Nat-Literal]
        // The recursor on numeral `n`, by `n` steps up from `0` rather than
        // `n` nested calls down to it.
        Val::Nat(n) => {
            let zero = iota(sig, rec.clone(), Val::Constructor(numeral_constructor(sig, 0)));
            let succ = numeral_constructor(sig, 1);
            let method = rec.method(sig, succ.index);
            (0..n).fold(zero, |below, k| apply(sig, apply(sig, method.clone(), Val::Nat(k)), below))
        }
        _ => unreachable!("the recursor's major premise is not a value of its type"),
    }
}

/// The induction hypothesis for recursive field `field` of `c`, a member
/// at position `member` of the block: that member's recursor on it, or for
/// `f: (a: A) -> D params ys` the function `\a => D.elim ... ys (f a)`.
fn hypothesis(sig: &Signature, rec: &Rc<RecursorArgs>, c: &Rc<ConstructorVal>, field: usize, member: usize) -> Val {
    let decl = sig.data(rec.data);
    let ctor = &decl.constructors[c.index];
    let names: Rc<[Name]> = recursive_shape(&ctor.surface[field].ty).0.iter().map(|b| b.name.clone()).collect();
    let ys = Rc::new(recursive_indices(decl.uniform, ctor, field));
    let target = decl.block[member];
    let (rec, c) = (rec.clone(), c.clone());
    let done = Rc::new(move |sig: &Signature, branch: Vec<Val>| {
        let u = sig.data(rec.data).uniform;
        let env = c.params[..u].iter().chain(&c.fields[..field]).chain(&branch);
        let env = env.fold(Env::with_levels(c.levels.clone()), |env, v| env.extend(v.clone()));
        let mut args = rec.shared(sig).to_vec();
        args.extend(ys.iter().map(|y| eval(sig, &env, y)));
        let inner = RecursorArgs { data: target, levels: rec.levels.clone(), args };
        let major = branch.into_iter().fold(c.fields[field].clone(), |f, a| apply(sig, f, a));
        iota(sig, Rc::new(inner), major)
    });
    curry(names, Vec::new(), done, sig)
}

/// The type of field `index` of a constructor, given the parameters and the
/// fields before it.
pub fn field_type(sig: &Signature, c: &ConstructorVal, index: usize, earlier: &[Val]) -> Val {
    let decl = sig.data(c.data);
    let field = &decl.constructors[c.index].fields[index];
    let env = c.params.iter().chain(earlier).fold(Env::with_levels(c.levels.clone()), |env, v| env.extend(v.clone()));
    eval(sig, &env, &field.ty)
}

/// The type of parameter `index` of an inductive type, given the earlier ones.
pub fn param_type(sig: &Signature, d: &DataVal, index: usize) -> Val {
    let decl = sig.data(d.data);
    let env = d.params[..index].iter().fold(Env::with_levels(d.levels.clone()), |env, v| env.extend(v.clone()));
    eval(sig, &env, &decl.params[index].ty)
}

/// The sort of an inductive type at its levels.
pub fn data_level(sig: &Signature, d: &DataVal) -> Level {
    sig.data(d.data).level.instantiate(&d.levels)
}

// Note [Indexed families are forded]
//
// An indexed family is elaborated as CIC^obs does it (Pujet, Leray and
// Tabareau, TOPLAS 2025, Section 4.2): its indices become parameters that
// the constructors do not fix, and each constructor gets one more field per
// index, the equality of the index its result states with the actual one.
// `Cons: {m: Nat, h: a, t: Vec a m} -> Vec a Nat.Succ.{ m }` is stored as
// `Cons: {m: Nat, h: a, t: Vec a m, n_eq: Nat.Succ.{ m } ~ n}` of `Vec a n`.
//
// The user sees the family as written. The constructor global takes the
// fields as written and fills in the index its result states, with the
// irrelevant witness for the equality (`canonical`). The recursor has the
// indexed motive `(indices) -> D params indices -> @Type m`, and its method
// for a constructor returns `motive ys D.Tag.{ fields }` at the constructor's
// own indices `ys`; iota casts that to `motive xs v` at the value's indices `xs`.
// For a canonical value the two types are convertible, so Cast-Refl makes
// the cast invisible, which is why CIC^obs needs Cast-Refl in conversion
// before fording computes. A value cast to indices that are only
// propositionally equal is a constructor at other indices; quote prints it as
// that cast of the constructor.
//
// Index types may depend on the parameters but not on earlier indices, so
// each equality field is homogeneous; and an index must be data, since
// equality is not formed at a proposition. Lifting the first restriction
// needs heterogeneous equality fields (#490).
// See Rule [Data-Ford].
