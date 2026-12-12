//! Strict positivity of declared types: a struct or union occurs in its own
//! fields only where a value of it is built, never where one is taken.
//!
//! [`Checker::check_positivity`] groups the module's structs, unions and
//! effects that mention each other into blocks (Tarjan) and walks every field
//! of every type in a block, over the field's elaborated type with the written
//! one beside it for the spans. Nesting through another type asks whether that
//! type holds its parameter strictly positively, which is the same walk over
//! its own fields, with the parameter in place of the block.
//!
//! See Note [Strict positivity].
//!
//! Entry point: [`Checker::check_positivity`].

use super::signatures::Shape;
use super::*;

// Note [Strict positivity]
//
// A type that takes itself as an argument, `Bad = Mk: { Bad -> Bad }`, gives
// a looping term without recursion: `\b => is b | .Mk.{ f } => f b` applied
// to `Mk` of itself never returns, and the kernel, which reads such a term as
// a proof, would prove anything with it. So a declared type may occur in its
// own fields only strictly positively, the positions of the kernel's
// Positivity-Restricted, Positivity-Branching, Data-Nested, Data-Mutual and
// Positivity-Eff rules, read compositionally. An occurrence of the block `B`
// (the type and the types and effects declared through it) is accepted:
//
// * as a field, `D`, or in a tuple or a record of fields;
// * as what a function returns, `A -> D`, with `A` free of `B`;
// * as what a computation returns, `A -> <r> D`, with `A` and the row `r`
//   free of `B`: `@Eff r` is the free monad over `r`'s operations, which
//   holds its result at the leaves only. An effect whose operation mentions
//   `D` may hand one to the computation, so a row that names one, or passes
//   `D` to an effect, is refused;
// * as an argument of another type that holds that parameter strictly
//   positively, `List D`, `@Vec D`, `Opt (List D)`. A declared type's
//   parameter is strictly positive when the same walk over its fields, with
//   the parameter for the block, accepts them all: computed as a greatest
//   fixpoint, so `List a` holds `a` positively through its own `List a`.
//   An index is never such a position;
// * the arguments of a recursive occurrence, `D x`, do not mention `B`, and a
//   constructor's stated result has no index that mentions it.
//
// The builtin formers are taken by what they hold (`BUILTIN_POLARITY`):
// `@Vec a` and `@Tensor n a` are containers and `@Future a` a value still
// being computed, so each holds `a` positively. `@Chan a` and `@TVar a` are
// locations: to pure code each is an address, read and written only through
// the operations of `<STM>` and `<Async>`, which the kernel takes as opaque
// computations. So in the kernel's model a `@TVar a` holds no `a`, its
// parameter only types the store at that address, and a type may hold a
// location of itself anywhere (`next: @TVar (Opt Node)`). The circle through
// the store gives at most a computation that does not end, inside effectful
// code, as general recursion does (#546). A former with no fields to look at
// (a type variable applied, a proposition) holds nothing positively.
//
// Ares has no codata to exempt: a structure that unfolds without end is an
// inductive type whose recursive slots are lazy, or one that holds the rest
// as `{} -> D` or `{} -> <r> D`, and each is strictly positive. Guardedness
// would not help a negative occurrence in any case: `D -> {}` is no functor,
// inductive or coinductive.
// See Note [Lazy constructor slots].
//
// The kernel reads the same positions syntactically, a builtin container, a
// tuple, a location and a nested occurrence under a computation as plain
// fields by the same table (Rule Positivity-Former), and names, rather than
// checks, a declaration whose shape it does not recognise yet (a non-uniform
// occurrence, a nested family with indices); the frontend's rule is the
// semantic one those shapes approximate. Both count an effect as mentioning what its operations
// reach, the kernel by the reach the elaborator records for each label.
// See Rule [Positivity-Eff].

/// How a builtin former holds one of its parameters.
/// See Note [Strict positivity].
#[derive(Clone, Copy, PartialEq, Eq)]
enum Polarity {
    /// Strictly positively, as a container holds its elements.
    Positive,
    /// Not at all: the parameter of a location types the store at its
    /// address, so an occurrence there is no occurrence.
    Phantom,
    /// Other than strictly positively.
    Negative,
}

/// The builtin type formers that take types, with how each holds each of
/// its parameters. See Note [Strict positivity].
const BUILTIN_POLARITY: &[(&str, &[Polarity])] = &[
    ("@Vec", &[Polarity::Positive]),
    (TENSOR, &[Polarity::Positive, Polarity::Positive]),
    ("@Future", &[Polarity::Positive]),
    ("@Chan", &[Polarity::Phantom]),
    ("@TVar", &[Polarity::Phantom]),
];

fn builtin_polarity(name: &str) -> Option<&'static [Polarity]> {
    BUILTIN_POLARITY.iter().find(|(n, _)| *n == name).map(|(_, p)| *p)
}

/// What an occurrence of the block is looked for: the block's types and
/// effects by name, or a declaration's parameter as its variable.
struct Targets {
    names: HashSet<StrId>,
    vars: Vec<VarId>,
}

/// Why an occurrence is not strictly positive.
enum Negative {
    /// To the left of an arrow.
    Domain,
    /// In the effects of an arrow: the effect of the block it names, else
    /// the effect whose arguments mention the block.
    Effects(Option<StrId>, Option<StrId>),
    /// In an argument of a recursive occurrence of `0`.
    OwnArgument(StrId),
    /// Under the former `0`, whose parameter `1` is not strictly positive.
    Former(StrId, usize),
    /// In an index of the family `0`.
    Index(StrId),
    /// In an index of a constructor's stated result.
    ResultIndex,
    /// Under something applied that shows no fields: a type variable, a
    /// proposition.
    Opaque(String),
}

/// An occurrence that is not strictly positive: the part of the field's
/// type that holds it, and where that is written.
struct Occurrence {
    part: Type,
    at: Option<Span>,
    why: Negative,
}

/// A declared type's fields, elaborated over fresh variables for its
/// parameters, each with its written type, and the indices of each
/// constructor's stated result.
struct DeclFields {
    params: Vec<Type>,
    fields: Vec<(Type, Aol<Expr>)>,
    indices: Vec<(Type, Aol<Expr>)>,
}

/// What one module's check remembers: each declaration's fields once
/// elaborated, the parameters decided, and the ones assumed positive while
/// their own fields are walked. See Note [Strict positivity].
#[derive(Default)]
struct Positivity {
    decls: HashMap<StrId, Rc<DeclFields>>,
    decided: HashMap<(StrId, usize), bool>,
    assumed: Vec<(StrId, usize)>,
    tentative: Vec<(StrId, usize)>,
}

impl<'a> Checker<'a> {
    /// Refuse a struct or union of this module in which a member of its
    /// block occurs other than strictly positively.
    /// See Note [Strict positivity].
    // Rule [Frontend-Positivity]
    pub(super) fn check_positivity(&mut self, program: &Program) -> Result<()> {
        let saved_unknown = self.unknown_type.take();
        let universe_errors = self.universe_errors.len();
        let result = self.positivity_of(program);
        self.unknown_type = saved_unknown;
        self.universe_errors.truncate(universe_errors);
        result
    }

    fn positivity_of(&mut self, program: &Program) -> Result<()> {
        let mut st = Positivity::default();
        let mut nodes: Vec<(StrId, bool)> = Vec::new();
        for item in self.ast.slice(program.items) {
            match item {
                Item::Struct { name, .. } | Item::Union { name, .. } if !self.pending_types.contains(name) => nodes.push((*name, false)),
                Item::Effect { name, .. } => nodes.push((*name, true)),
                _ => {}
            }
        }
        let index: HashMap<StrId, usize> = nodes.iter().enumerate().map(|(i, (n, _))| (*n, i)).collect();
        let mut graph: Vec<Vec<usize>> = Vec::with_capacity(nodes.len());
        for &(name, effect) in &nodes {
            let mut names = Vec::new();
            if effect {
                let ops: Vec<Type> = self.effect_ops.get(&name).map(|ops| ops.values().copied().collect()).unwrap_or_default();
                for t in ops {
                    self.collect_names(t, &mut names);
                }
            } else if let Some(decl) = self.decl_fields(name, &mut st) {
                for &(t, _) in decl.fields.iter().chain(&decl.indices) {
                    self.collect_names(t, &mut names);
                }
            }
            let mut out: Vec<usize> = names.iter().filter_map(|n| index.get(n).copied()).filter(|&j| !(effect && nodes[j].0 == name)).collect();
            out.sort_unstable();
            out.dedup();
            graph.push(out);
        }
        let mut block_of: HashMap<StrId, Vec<StrId>> = HashMap::new();
        for component in utilities::tarjan::strongly_connected_components(&graph) {
            let names: Vec<StrId> = component.iter().map(|&i| nodes[i].0).collect();
            for &i in &component {
                block_of.insert(nodes[i].0, names.clone());
            }
        }
        for &(name, effect) in &nodes {
            if effect {
                continue;
            }
            let Some(decl) = self.decl_fields(name, &mut st) else { continue };
            let block = &block_of[&name];
            let targets = Targets { names: block.iter().copied().collect(), vars: Vec::new() };
            let mut found = None;
            for &(t, written) in &decl.fields {
                if let Some(occ) = self.strict(t, Some(written), &targets, &mut st) {
                    found = Some((occ, written));
                    break;
                }
            }
            if found.is_none() {
                for &(t, written) in &decl.indices {
                    if self.mentions(t, &targets) {
                        found = Some((Occurrence { part: t, at: self.ast.expr_span(written), why: Negative::ResultIndex }, written));
                        break;
                    }
                }
            }
            if let Some((occ, written)) = found {
                return Err(self.non_positive(name, block, &nodes, occ, written));
            }
        }
        Ok(())
    }

    /// The types and effects `t` names, its row labels included.
    fn collect_names(&self, t: Type, out: &mut Vec<StrId>) {
        let t = self.unifier.resolve(t);
        let types = &self.unifier.types;
        match types.node(t) {
            TypeNode::Con(c) => out.push(c),
            TypeNode::App(a, b) | TypeNode::NatAdd(a, b) | TypeNode::NatMul(a, b) | TypeNode::LevelMax(a, b) => {
                self.collect_names(a, out);
                self.collect_names(b, out);
            }
            TypeNode::Arrow(a, b, r) | TypeNode::RowExtend(a, b, r) => {
                self.collect_names(a, out);
                self.collect_names(b, out);
                self.collect_names(r, out);
            }
            TypeNode::RowField(_, a, r) => {
                self.collect_names(a, out);
                self.collect_names(r, out);
            }
            TypeNode::Record(r) | TypeNode::LevelAdd(r, _) => self.collect_names(r, out),
            TypeNode::Tuple(items) => {
                for i in types.items(items) {
                    self.collect_names(i, out);
                }
            }
            TypeNode::Var(_) | TypeNode::Nat(_) | TypeNode::Level(_) | TypeNode::RowEmpty | TypeNode::Alias(..) => {}
        }
    }

    /// Whether `t` mentions one of `targets`.
    fn mentions(&self, t: Type, targets: &Targets) -> bool {
        let t = self.unifier.resolve(t);
        let types = &self.unifier.types;
        match types.node(t) {
            TypeNode::Var(v) => targets.vars.contains(&v),
            TypeNode::Con(c) => targets.names.contains(&c),
            TypeNode::App(..) => {
                let (head, args) = self.type_spine(t);
                let polarity = match types.node(head) {
                    TypeNode::Con(c) => builtin_polarity(c.as_str()).unwrap_or(&[]),
                    _ => &[],
                };
                let phantom = |i: usize| polarity.get(i) == Some(&Polarity::Phantom);
                self.mentions(head, targets) || args.iter().enumerate().any(|(i, &a)| !phantom(i) && self.mentions(a, targets))
            }
            TypeNode::NatAdd(a, b) | TypeNode::NatMul(a, b) | TypeNode::LevelMax(a, b) => self.mentions(a, targets) || self.mentions(b, targets),
            TypeNode::Arrow(a, b, r) | TypeNode::RowExtend(a, b, r) => {
                self.mentions(a, targets) || self.mentions(b, targets) || self.mentions(r, targets)
            }
            TypeNode::RowField(_, a, r) => self.mentions(a, targets) || self.mentions(r, targets),
            TypeNode::Record(r) | TypeNode::LevelAdd(r, _) => self.mentions(r, targets),
            TypeNode::Tuple(items) => types.items(items).into_iter().any(|i| self.mentions(i, targets)),
            TypeNode::Nat(_) | TypeNode::Level(_) | TypeNode::RowEmpty | TypeNode::Alias(..) => false,
        }
    }

    /// The first occurrence of `targets` in `t` that is not strictly
    /// positive, with `written` the type as written where it still lines up
    /// with `t`. See Note [Strict positivity].
    fn strict(&mut self, t: Type, written: Option<Aol<Expr>>, targets: &Targets, st: &mut Positivity) -> Option<Occurrence> {
        if !self.mentions(t, targets) {
            return None;
        }
        let t = self.unifier.resolve(t);
        let shape = written.map(|w| self.shape(w));
        let span = written.and_then(|w| self.written_span(w));
        // Written where the alias is used: its unfolding has no spans of its own.
        let unfolded = matches!(self.unifier.types.node_raw(t), TypeNode::Alias(..));
        let shape = if unfolded { None } else { shape };
        let here = |why| Some(Occurrence { part: t, at: span, why });
        match self.unifier.types.node(t) {
            TypeNode::Con(_) | TypeNode::Var(_) => None,
            TypeNode::Arrow(from, to, row) => {
                let (w_from, w_row, w_to) = match shape {
                    Some(Shape::Arrow { from, effect, to, .. }) => (Some(from), effect, Some(to)),
                    _ => (None, None, None),
                };
                if self.mentions(from, targets) {
                    let at = w_from.and_then(|w| self.written_span(w)).or(span);
                    return Some(Occurrence { part: from, at, why: Negative::Domain });
                }
                if self.mentions(row, targets) {
                    let (label, entry) = self.row_occurrence(row, targets);
                    let written_entry = w_row.as_ref().and_then(|r| {
                        let entries = self.ast.slice(r.entries);
                        entries.iter().find(|e| label.is_some_and(|l| e.name == l) || entry.is_some_and(|l| e.name == l)).map(|e| e.span)
                    });
                    return Some(Occurrence { part: row, at: written_entry.or(span), why: Negative::Effects(label, entry) });
                }
                self.strict(to, w_to, targets, st)
            }
            TypeNode::Tuple(items) => {
                let items = self.unifier.types.items(items);
                let written: Vec<Option<Aol<Expr>>> = match shape {
                    Some(Shape::Tuple(ws)) if ws.len() == items.len() => ws.into_iter().map(Some).collect(),
                    _ => vec![None; items.len()],
                };
                items.into_iter().zip(written).find_map(|(i, w)| self.strict(i, w, targets, st)).map(|o| self.at_least(o, span))
            }
            TypeNode::Record(row) => {
                let fields = match shape {
                    Some(Shape::Record { fields, .. }) => fields,
                    _ => Vec::new(),
                };
                let mut row = row;
                loop {
                    row = self.unifier.resolve(row);
                    match self.unifier.types.node(row) {
                        TypeNode::RowField(label, ty, rest) => {
                            let w = fields.iter().find(|f| f.0 == label).map(|f| f.1);
                            if let Some(o) = self.strict(ty, w, targets, st) {
                                return Some(self.at_least(o, span));
                            }
                            row = rest;
                        }
                        TypeNode::RowEmpty => return None,
                        _ => return here(Negative::Opaque(self.unifier.show(t))),
                    }
                }
            }
            TypeNode::App(..) => {
                let (head, args) = self.type_spine(t);
                let w_args: Vec<Option<Aol<Expr>>> = match written.filter(|_| !unfolded) {
                    Some(w) => {
                        let (_, ws) = self.written_spine(w);
                        match self.shape(w) {
                            Shape::Sized { size, elem } if args.len() == 2 => vec![Some(size), Some(elem)],
                            _ if ws.len() == args.len() => ws.into_iter().map(Some).collect(),
                            _ => vec![None; args.len()],
                        }
                    }
                    None => vec![None; args.len()],
                };
                let TypeNode::Con(former) = self.unifier.types.node(self.unifier.resolve(head)) else {
                    return here(Negative::Opaque(self.unifier.show(head)));
                };
                let polarity = builtin_polarity(former.as_str()).unwrap_or(&[]);
                for (i, (&a, w)) in args.iter().zip(w_args).enumerate() {
                    if polarity.get(i) == Some(&Polarity::Phantom) || !self.mentions(a, targets) {
                        continue;
                    }
                    let at = w.and_then(|w| self.written_span(w)).or(span);
                    if targets.names.contains(&former) {
                        return Some(Occurrence { part: a, at, why: Negative::OwnArgument(former) });
                    }
                    if self.unions.get(&former).is_some_and(|u| i >= u.uniform) {
                        return Some(Occurrence { part: a, at, why: Negative::Index(former) });
                    }
                    let known = self.structs.contains_key(&former) || self.unions.contains_key(&former) || builtin_polarity(former.as_str()).is_some();
                    if !known {
                        return here(Negative::Opaque(former.to_string()));
                    }
                    if !self.param_positive(former, i, st) {
                        return Some(Occurrence { part: a, at, why: Negative::Former(former, i) });
                    }
                    if let Some(o) = self.strict(a, w, targets, st) {
                        return Some(o);
                    }
                }
                None
            }
            _ => here(Negative::Opaque(self.unifier.show(t))),
        }
    }

    /// An occurrence found inside a part with no span of its own is where
    /// the whole is written.
    fn at_least(&self, o: Occurrence, span: Option<Span>) -> Occurrence {
        Occurrence { at: o.at.or(span), ..o }
    }

    /// The head of an elaborated application and its arguments, in order.
    fn type_spine(&self, t: Type) -> (Type, Vec<Type>) {
        let mut args = Vec::new();
        let mut head = self.unifier.resolve(t);
        while let TypeNode::App(h, a) = self.unifier.types.node(head) {
            args.push(a);
            head = self.unifier.resolve(h);
        }
        args.reverse();
        (head, args)
    }

    /// The effect of `row` that is one of `targets`, or else the one whose
    /// arguments mention them.
    fn row_occurrence(&self, row: Type, targets: &Targets) -> (Option<StrId>, Option<StrId>) {
        let mut row = self.unifier.resolve(row);
        let mut by_args = None;
        while let TypeNode::RowExtend(label, args, rest) = self.unifier.types.node(row) {
            let name = self.unifier.types.label_name(self.unifier.resolve(label));
            if name.is_some_and(|n| targets.names.contains(&n)) {
                return (name, name);
            }
            if by_args.is_none() && self.mentions(args, targets) {
                by_args = name;
            }
            row = self.unifier.resolve(rest);
        }
        (None, by_args)
    }

    /// Whether the declared type `former` holds its parameter `i` strictly
    /// positively in every field, assuming so of the parameters whose walk
    /// is under way. See Note [Strict positivity].
    fn param_positive(&mut self, former: StrId, i: usize, st: &mut Positivity) -> bool {
        if let Some(p) = builtin_polarity(former.as_str()) {
            return p.get(i).is_some_and(|p| *p != Polarity::Negative);
        }
        let key = (former, i);
        if let Some(&b) = st.decided.get(&key) {
            return b;
        }
        if st.assumed.contains(&key) {
            return true;
        }
        let Some(decl) = self.decl_fields(former, st) else { return false };
        let Some(&param) = decl.params.get(i) else { return false };
        let TypeNode::Var(v) = self.unifier.types.node(param) else { return false };
        let targets = Targets { names: HashSet::new(), vars: vec![v] };
        st.assumed.push(key);
        let mut ok = decl.indices.iter().all(|&(t, _)| !self.mentions(t, &targets));
        for &(t, _) in &decl.fields {
            if !ok {
                break;
            }
            ok = self.strict(t, None, &targets, st).is_none();
        }
        st.assumed.pop();
        // A refusal is final; an acceptance stands once no assumption it
        // rested on is still open.
        if !ok {
            st.decided.insert(key, false);
        } else if st.assumed.is_empty() {
            st.decided.insert(key, true);
            for k in std::mem::take(&mut st.tentative) {
                st.decided.insert(k, true);
            }
        } else {
            st.tentative.push(key);
        }
        if st.assumed.is_empty() && !ok {
            st.tentative.clear();
        }
        ok
    }

    /// The fields of the struct or union `name`, elaborated once.
    fn decl_fields(&mut self, name: StrId, st: &mut Positivity) -> Option<Rc<DeclFields>> {
        if let Some(d) = st.decls.get(&name) {
            return Some(d.clone());
        }
        let (params, kinds, members, results): (Vec<StrId>, Vec<ParamKind>, Vec<(Aol<Expr>, Vec<(StrId, ParamKind)>)>, Vec<(Aol<Expr>, Vec<(StrId, ParamKind)>)>) =
            if let Some(info) = self.structs.get(&name) {
                (info.params.clone(), info.kinds.clone(), info.fields.iter().map(|(_, t)| (*t, Vec::new())).collect(), Vec::new())
            } else if let Some(info) = self.unions.get(&name) {
                let members = info.variants.iter().flat_map(|v| v.payload.iter().map(|(_, t)| (*t, v.own.clone()))).collect();
                let results = info.variants.iter().filter_map(|v| v.result.map(|r| (r, v.own.clone()))).collect();
                (info.params.clone(), info.kinds.clone(), members, results)
            } else {
                return None;
            };
        let uniform = self.unions.get(&name).map_or(params.len(), |u| u.uniform);
        let mut tvars = HashMap::new();
        let mut vars = Vec::new();
        for (p, k) in params.iter().zip(&kinds) {
            let v = self.fresh_of(*k);
            tvars.insert(*p, v);
            vars.push(v);
        }
        let own_vars = |c: &mut Self, own: &[(StrId, ParamKind)], written: Aol<Expr>| {
            let mut tv = tvars.clone();
            tv.extend(c.sig_tvars(written));
            for (n, k) in own {
                let v = c.fresh_of(*k);
                tv.insert(*n, v);
            }
            tv
        };
        let mut fields = Vec::new();
        for (written, own) in members {
            let mut tv = own_vars(self, &own, written);
            fields.push((self.elaborate(written, &mut tv), written));
        }
        let mut indices = Vec::new();
        for (written, own) in results {
            let mut tv = own_vars(self, &own, written);
            let t = self.elaborate(written, &mut tv);
            let (_, args) = self.type_spine(t);
            let (_, written_args) = self.written_spine(written);
            for (j, a) in args.into_iter().enumerate().skip(uniform) {
                let w = match written_args.get(j) {
                    Some(w) => *w,
                    _ => written,
                };
                indices.push((a, w));
            }
        }
        let decl = Rc::new(DeclFields { params: vars, fields, indices });
        st.decls.insert(name, decl.clone());
        Some(decl)
    }

    /// The diagnostic for an occurrence of `name`'s block that is not
    /// strictly positive, naming the member that occurs.
    /// See Note [Strict positivity].
    fn non_positive(&self, name: StrId, block: &[StrId], nodes: &[(StrId, bool)], occ: Occurrence, field: Aol<Expr>) -> Diagnostic {
        let span = occ.at.or_else(|| self.ast.expr_span(field)).unwrap_or(Span::at(0));
        let types: Vec<StrId> = nodes.iter().filter(|(n, e)| !e && block.contains(n)).map(|(n, _)| *n).collect();
        let effects: Vec<StrId> = nodes.iter().filter(|(n, e)| *e && block.contains(n)).map(|(n, _)| *n).collect();
        let mut named = Vec::new();
        self.collect_names(occ.part, &mut named);
        let who = named.into_iter().find(|n| types.contains(n)).unwrap_or(name);
        let what = format!("`{who}`");
        let place = match who == name {
            true => "its own declaration".to_string(),
            false => format!("the declaration of `{name}`"),
        };
        let mut d = match occ.why {
            Negative::Domain => diag!(
                Code::NonPositiveType, span, 0,
                "{what} occurs to the left of an arrow in {place}";
                note: "a function takes what is left of its arrow, so a value of `{name}` would hold a function that takes {what}, which is not a strictly positive position";
                help: "make the argument's type a parameter of `{name}`, or hold the function's data in place of the function"
            ),
            Negative::Effects(Some(effect), _) => diag!(
                Code::NonPositiveType, span, 0,
                "`{effect}` occurs in the effects of an arrow in the declaration of `{name}`";
                note: "`{effect}` mentions `{name}`, so an operation can hand one to the computation, which takes it as an argument would; a computation `A -> <r> {name}` is strictly positive only when `r` does not mention `{name}`";
                help: "declare `{effect}` without `{name}`, or return the value as the computation's result"
            ),
            Negative::Effects(None, effect) => {
                let effect = effect.map_or("an effect".to_string(), |e| format!("`{e}`"));
                diag!(
                    Code::NonPositiveType, span, 0,
                    "{what} occurs in the effects of an arrow in {place}";
                    note: "{effect} is given {what}, so an operation can hand one to the computation, which takes it as an argument would; a computation `A -> <r> {name}` is strictly positive only when `r` does not mention `{name}`";
                    help: "return the value as the computation's result"
                )
            }
            Negative::OwnArgument(former) => diag!(
                Code::NonPositiveType, span, 0,
                "{what} occurs in an argument of `{former}` in {place}";
                note: "a recursive occurrence takes arguments that do not mention the types declared with it"
            ),
            Negative::Former(former, i) => {
                let note = match builtin_polarity(former.as_str()) {
                    Some(_) => format!("`{former}` is a builtin that does not hold its parameter strictly positively"),
                    None => {
                        let param = self.decl_param_name(former, i).map_or(format!("parameter {}", i + 1), |p| format!("parameter `{p}`"));
                        format!("`{former}` holds its {param} other than strictly positively: to the left of an arrow, in an effect, or under such a type")
                    }
                };
                diag!(
                    Code::NonPositiveType, span, 0,
                    "{what} occurs under `{former}` in {place}, which does not hold it strictly positively";
                    note: "{note}";
                    help: "hold {what} in a type that only returns its parameter, such as `@Vec` or a union over it"
                )
            }
            Negative::Index(family) => diag!(
                Code::NonPositiveType, span, 0,
                "{what} occurs in an index of `{family}` in {place}";
                note: "a family's constructors fix its indices, so an index is not a strictly positive position; only a parameter nests a type"
            ),
            Negative::ResultIndex => diag!(
                Code::NonPositiveType, span, 0,
                "{what} occurs in an index of a constructor's result in {place}";
                note: "a constructor fixes its result's indices, so an index is not a strictly positive position"
            ),
            Negative::Opaque(former) if former == ty::PROP_EQ => diag!(
                Code::NonPositiveType, span, 0,
                "{what} occurs in a proposition in {place}";
                note: "a proposition `a ~ b` compares its sides, which takes them as arguments, so neither side is a strictly positive position"
            ),
            Negative::Opaque(former) => diag!(
                Code::NonPositiveType, span, 0,
                "{what} occurs under `{former}` in {place}, which shows no fields";
                note: "only a declared type or a builtin container shows how it holds its parameters, so `{former}` may take {what} as an argument"
            ),
        };
        if types.len() > 1 || !effects.is_empty() {
            let mut all: Vec<String> = types.iter().chain(&effects).map(|n| format!("`{n}`")).collect();
            let last = all.pop().expect("a block has a member");
            d = d.with_note(format!("{} and {last} are declared through each other, so an occurrence of any of them counts", all.join(", ")));
        }
        d
    }

    /// The name of a declared type's parameter `i`.
    fn decl_param_name(&self, former: StrId, i: usize) -> Option<StrId> {
        let params = match (self.structs.get(&former), self.unions.get(&former)) {
            (Some(s), _) => &s.params,
            (_, Some(u)) => &u.params,
            _ => return None,
        };
        params.get(i).copied()
    }
}
