//! Effectful code as kernel computations: the monad over `@Comp`, typed
//! operations and handlers, and the coercions effect subsumption needs.
//! See Note [Effectful code as computations].
//!
//! Entry points: `Elab::term` (a body in its scope's row), `Elab::handle`.

use std::rc::Rc;

use frontend::typing::Handled;
use frontend::{Expr, FieldDecl, Handler, Item as AstItem, SliceSlot, Type, TypeNode, UseField};
use frontend::typing::unify::levels::ParamLevel;
use utilities::{Aol, Span, StrId};

use super::{app, hole, level_above, raw, sort, var, Elab, Key, Out, Scope, COMP, EFF, LABEL, ROW};
use crate::syntax::{Item, ItemBody, Raw, RawArm, RawConstructor, RawKind, RawPattern};
use crate::term::Name;

// Note [Effectful code as computations]
//
// A function that performs effects returns a computation: `A -> <r> B` is
// `A -> @Comp r B`. See Note [Effects as opaque computations].
// Its body is elaborated in the row `r`, call by value, into the monad over
// `@Comp`:
//
//     @pure : (r: @Row) -> (a: @Type) -> a -> @Comp r a
//     @bind : (r: @Row) -> (a b: @Type) -> @Comp r a -> (a -> @Comp r b) -> @Comp r b
//     @lift : (r s: @Row) -> (a: @Type) -> @Sub r s -> @Comp r a -> @Comp s a
//
// each defined by a match on the row: at `@Row.Empty` they are the
// identity, application and `@pure`, so pure code stays as it is, and
// otherwise they are postulates over `@Eff`. A subexpression that performs
// effects is bound with `@bind` ahead of the code that uses its value, left
// to right; a call of a function whose row `q` is not the ambient row `r`
// is lifted into it, which needs a proof of `@Sub q r`: every label of `q`
// is in `r` (`@Member`), and a row variable that ends `q` ends `r` too.
// That is the frontend's subrow check (Unifier::subrow), stated.
//
// An operation is a postulate in any row that holds its effect,
//
//     E.op : (params) -> (own) -> (r: @Row) -> @Member (E params) r -> Arg -> @Comp r Res
//
// so each use has the type the checker gave it, with the row it was
// performed in. A handler of effects `E1 .. En` is one postulate too: the
// return clause and one clause per operation, each resuming with
// `k : Res -> @Comp r b`, take the body, a computation in
// `<E1 .., En | r>`, to one in `r`, the handler's own row. An operation
// the handler names no clause for is left to an outer handler of its
// effect (the frontend allows it when `r` holds the effect too): its
// method performs it again in `r` and resumes with what that gives. So no
// operation escapes a row that no longer says so.
//
// Rows keep their order. See Note [Effects as opaque computations].
// A handled body's row is the handled labels ahead of the handler's own
// row. A proof of `@Sub` relates two rows by membership, in any order, so
// where the same labels meet in two orders a lift reorders them. A row may
// name one effect twice (scoped labels): the handler of the first is the
// innermost, and the n-th occurrence of a label in one row is the n-th in
// the other.
//
// The postulates have a model: `@Eff r a` as the free monad over the
// operations of `r`, `@Eff.lift` as relabelling, a handler as its fold.
// The kernel does not run any of them. The model needs `@Eff r a` at the
// larger of `a`'s level and the row's, which is how the frontend sizes an
// effectful arrow (an operation generic in a type makes its effect large);
// the postulate puts it at `a`'s level, a gap left open (#569).
// See Rule [Effect-Postulates].

// Note [Rows bound once]
//
// The monad states the row of every step: `@bind`, `@pure` and `@lift`
// take it, and so do the proofs of `@Sub` and `@Member` a lift needs, each
// suffix of a row a term of its own. Written out at each use, the rows of
// an effectful parser are most of its elaborated body, and the kernel
// checks each copy again. So the body of each effectful lambda is
// elaborated with a frame that collects the rows it uses, and each
// distinct row is bound once by a `let` ahead of the body, its uses the
// name. A row is bound there only when every name it uses is a global's or
// a local already in scope there, so a row that mentions a variable bound
// inside the body is still written out. A `let` is a definition the kernel
// unfolds, so the types are the ones the rows written out would give; a
// recursive call does not pass it on, so it is not a parameter of a
// structural recursion. See Note [Matches lower to the recursor].

// Note [A clause's own types]
//
// An operation with types of its own, `read : &{ a: @Type } -> TVar a -> a`
// in `Stm`, is performed at whatever `a` each use chooses, so a handler
// clause for it sees `a` as an opaque type of its own, which the checker
// makes a rigid constant shown as "`a` of `Stm.read`", one per clause
// (`Unifier::instantiate_for_handler`). The clause's method takes the
// operation's own types first, as the handler's postulate states, so each
// rigid constant is that binder: the checker records the type each clause
// sees its operation at (`Handled::ops`), the operation's written type
// walked beside it gives the constant each own field became, and the
// clause's scope binds the constant's name, which no source name can be,
// to the binder. `attempt` in ARESxSTM resumes `Stm.read t` with
// `@stm_read t : a`, at the clause's `a`.

/// Whether a type mismatch, by its message, sets two types apart that
/// differ only in the order of an effect row's labels.
pub(super) fn reordered(msg: &str) -> bool {
    let Some(rest) = msg.strip_prefix("expected `") else { return false };
    let Some((expected, found)) = rest.split_once("`, found `") else { return false };
    let found = found.strip_suffix('`').unwrap_or(found);
    let tokens = |t: &str| {
        let mut v: Vec<String> = t.split(|c: char| c.is_whitespace() || "{},()".contains(c)).filter(|s| !s.is_empty()).map(String::from).collect();
        v.sort();
        v
    };
    expected != found && expected.contains("@Row.Extend") && !expected.contains("@Fields.Extend") && tokens(expected) == tokens(found)
}

const MEMBER: &str = "@Member";
const SUB: &str = "@Sub";
const PURE: &str = "@pure";
const BIND: &str = "@bind";
const LIFT: &str = "@lift";

/// Whether every name `row` uses is a global's (qualified, or one of the
/// compiler's `@` names) or one of `known`, the locals in scope where it
/// would be bound, and nothing else that could not be compared.
fn shape_names_ok(row: &Raw, known: &[Name]) -> bool {
    match &row.kind {
        RawKind::Var(n, levels) => levels.is_empty() && (n.contains('.') || n.starts_with('@') || known.contains(n)),
        RawKind::App(f, a) => shape_names_ok(f, known) && shape_names_ok(a, known),
        RawKind::Nat(_) | RawKind::Sort(crate::syntax::RawLevel::Num(_)) => true,
        _ => false,
    }
}

/// A row as the elaboration reads it: each label with its name, then the
/// row variable it ends in, if open.
#[derive(Clone, Debug, Default)]
pub(super) struct RowShape {
    pub entries: Vec<(String, Raw)>,
    pub tail: Option<Name>,
}

impl RowShape {
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty() && self.tail.is_none()
    }

    /// Whether the two rows are one term: the same labels in the same order
    /// and the same tail. Labels of one name in two rows the frontend
    /// relates carry the same arguments.
    fn same(&self, other: &RowShape) -> bool {
        self.tail == other.tail && self.entries.iter().map(|e| &e.0).eq(other.entries.iter().map(|e| &e.0))
    }
}

/// One step of a computation: a value, or a computation in the ambient row.
enum Step {
    Value(Raw),
    Comp(Raw),
}

/// A computation bound ahead of the code that uses its value: the name,
/// the computation and its value's type.
pub(super) type Bound = (Name, Raw, Raw);

fn pi(name: &str, dom: Raw, cod: Raw, span: Span) -> Raw {
    raw(RawKind::Pi(name.into(), Box::new(dom), Box::new(cod)), span)
}

fn lam(name: &str, body: Raw, span: Span) -> Raw {
    raw(RawKind::Lam(name.into(), None, Box::new(body)), span)
}

fn apps(head: Raw, args: impl IntoIterator<Item = Raw>) -> Raw {
    args.into_iter().fold(head, app)
}

impl<'a> Elab<'_, 'a, '_> {
    // ## The monad

    // Rule [Effect-Postulates]
    /// `@Member`, `@Sub`, `@pure`, `@bind` and `@lift`, with the postulates
    /// they reduce to, defined the first time a computation needs them.
    fn effect_prelude(&mut self, span: Span) -> Out<()> {
        if self.items.defines(LIFT) {
            return Ok(());
        }
        self.row_type(span)?;
        let emit_at = |elab: &mut Self, name: &str, levels: &[&str], ty: Raw, body: ItemBody| {
            let level_params = levels.iter().map(|l| (Name::from(*l), span)).collect();
            let item = Item { name: name.into(), span, level_params, ty, body };
            elab.emit(item).map_err(|d| format!("the kernel refuses `{name}`: {}", d.root().msg))
        };
        let emit = |elab: &mut Self, name: &str, ty: Raw, body: ItemBody| emit_at(elab, name, &[], ty, body);
        let v = |n: &str| var(n, span);
        let row = || var(ROW, span);
        let label = || var(LABEL, span);
        let ty1 = || sort(1, span);
        // The values a computation returns are of types at any level.
        let any = |l: &str| raw(RawKind::Sort(level_above(l, span)), span);
        let extend = |l: Raw, r: Raw| apps(var("@Row.Extend", span), [l, r]);
        let ctor = |name: &str, fields: Vec<(&str, Raw)>, result: Raw| RawConstructor {
            name: name.into(),
            span,
            fields: fields.into_iter().map(|(n, t)| (Name::from(n), t)).collect(),
            result: Some(result),
        };

        let member = |l: Raw, r: Raw| apps(var(MEMBER, span), [l, r]);
        let ctors = vec![
            ctor("here", vec![("l", label()), ("r", row())], member(v("l"), extend(v("l"), v("r")))),
            ctor("there", vec![("l", label()), ("l2", label()), ("r", row()), ("m", member(v("l"), v("r")))], member(v("l"), extend(v("l2"), v("r")))),
        ];
        emit(self, MEMBER, pi("l", label(), pi("r", row(), ty1(), span), span), ItemBody::Data(ctors))?;

        let sub = |r: Raw, s: Raw| apps(var(SUB, span), [r, s]);
        let ctors = vec![
            ctor("nil", vec![("s", row())], sub(v("@Row.Empty"), v("s"))),
            ctor("refl", vec![("r", row())], sub(v("r"), v("r"))),
            ctor("wk", vec![("l", label()), ("r", row()), ("s", row()), ("p", sub(v("r"), v("s")))], sub(v("r"), extend(v("l"), v("s")))),
            ctor(
                "cons",
                vec![("l", label()), ("r", row()), ("s", row()), ("m", member(v("l"), v("s"))), ("p", sub(v("r"), v("s")))],
                sub(extend(v("l"), v("r")), v("s")),
            ),
        ];
        emit(self, SUB, pi("r", row(), pi("s", row(), ty1(), span), span), ItemBody::Data(ctors))?;

        let comp = |r: Raw, a: Raw| apps(var(COMP, span), [r, a]);
        let eff = |r: Raw, a: Raw| apps(var(EFF, span), [r, a]);
        let arrow = |a: Raw, b: Raw| pi("_", a, b, span);
        // `match r | Empty => empty | Extend l t => extended (Extend l t)`.
        let on_row = |empty: Raw, extended: Raw| {
            let arm = |tag: &str, fields: Vec<(Option<Name>, Name)>, body: Raw| RawArm {
                pattern: RawPattern::Ctor { data: Some(ROW.into()), tag: tag.into(), fields },
                body,
                span,
            };
            let arms = vec![
                arm("Empty", Vec::new(), empty),
                arm("Extend", vec![(None, "l".into()), (None, "t".into())], extended),
            ];
            raw(RawKind::Match(Box::new(v("r")), arms), span)
        };
        let lt = || extend(v("l"), v("t"));

        let ty = pi("r", row(), pi("a", any("u"), arrow(v("a"), eff(v("r"), v("a"))), span), span);
        emit_at(self, "@Eff.pure", &["u"], ty, ItemBody::Axiom)?;
        let ty = pi("r", row(), pi("a", any("u"), arrow(v("a"), comp(v("r"), v("a"))), span), span);
        let body = lam("r", lam("a", on_row(lam("x", v("x"), span), lam("x", apps(v("@Eff.pure"), [lt(), v("a"), v("x")]), span)), span), span);
        emit_at(self, PURE, &["u"], ty, ItemBody::Definition(body))?;

        let bind_ty = |c: &dyn Fn(Raw, Raw) -> Raw| {
            let cont = arrow(v("a"), c(v("r"), v("b")));
            pi("r", row(), pi("a", any("u"), pi("b", any("w"), arrow(c(v("r"), v("a")), arrow(cont, c(v("r"), v("b")))), span), span), span)
        };
        emit_at(self, "@Eff.bind", &["u", "w"], bind_ty(&eff), ItemBody::Axiom)?;
        let extended = lam("m", lam("k", apps(v("@Eff.bind"), [lt(), v("a"), v("b"), v("m"), v("k")]), span), span);
        let body = lam("r", lam("a", lam("b", on_row(lam("m", lam("k", app(v("k"), v("m")), span), span), extended), span), span), span);
        emit_at(self, BIND, &["u", "w"], bind_ty(&comp), ItemBody::Definition(body))?;

        let lift_ty = |from: Raw| {
            pi("r", row(), pi("s", row(), pi("a", any("u"), arrow(sub(v("r"), v("s")), arrow(from, comp(v("s"), v("a")))), span), span), span)
        };
        emit_at(self, "@Eff.lift", &["u"], lift_ty(eff(v("r"), v("a"))), ItemBody::Axiom)?;
        let empty = lam("p", lam("m", apps(v(PURE), [v("s"), v("a"), v("m")]), span), span);
        let extended = lam("p", lam("m", apps(v("@Eff.lift"), [lt(), v("s"), v("a"), v("p"), v("m")]), span), span);
        let body = lam("r", lam("s", lam("a", on_row(empty, extended), span), span), span);
        emit_at(self, LIFT, &["u"], lift_ty(comp(v("r"), v("a"))), ItemBody::Definition(body))
    }

    /// A row as a term, its labels in the order given.
    pub(super) fn shape_raw(&mut self, shape: &RowShape, span: Span) -> Out<Raw> {
        self.row_type(span)?;
        let end = match &shape.tail {
            Some(t) => var(t, span),
            None => var("@Row.Empty", span),
        };
        let row = shape.entries.iter().rev().fold(end, |rest, (_, l)| apps(var("@Row.Extend", span), [l.clone(), rest]));
        Ok(self.shared_row(row, span))
    }

    /// Row `row`, bound once ahead of the innermost effectful lambda body
    /// when every name it uses is in scope there: the name it is bound to.
    /// See Note [Rows bound once].
    fn shared_row(&mut self, row: Raw, span: Span) -> Raw {
        let Some(frame) = self.row_frames.last_mut() else { return row };
        if shape_names_ok(&row, &frame.known) {
            if let Some((_, name)) = frame.rows.iter().find(|(r, _)| crate::syntax::same_raw(r, &row)) {
                return var(name, span);
            }
            if matches!(row.kind, RawKind::App(..)) {
                self.fresh += 1;
                let name: Name = format!("%row{}", self.fresh).into();
                let frame = self.row_frames.last_mut().expect("a frame");
                frame.rows.push((row, name.clone()));
                return var(&name, span);
            }
        }
        row
    }

    /// A row of the checker's, in its order.
    fn row_shape(&mut self, t: Type, scope: &Scope) -> Out<RowShape> {
        self.frontend_shape(t, &[], scope)
    }

    /// `v` as a computation in `row` returning `ty`.
    pub(super) fn pure_in(&mut self, row: &RowShape, ty: Raw, v: Raw, span: Span) -> Out<Raw> {
        if row.is_empty() {
            return Ok(v);
        }
        self.effect_prelude(span)?;
        Ok(apps(var(PURE, span), [self.shape_raw(row, span)?, ty, v]))
    }

    /// Computation `m`, in row `from`, as one in row `to`.
    fn lift_into(&mut self, from: &RowShape, to: &RowShape, ty: Raw, m: Raw, span: Span) -> Out<Raw> {
        if from.is_empty() {
            return self.pure_in(to, ty, m, span);
        }
        if from.same(to) {
            return Ok(m);
        }
        self.effect_prelude(span)?;
        let proof = self.sub_proof(from, to, span)?;
        Ok(apps(var(LIFT, span), [self.shape_raw(from, span)?, self.shape_raw(to, span)?, ty, proof, m]))
    }

    /// The computations `bound`, each bound ahead of the next, then `last`:
    /// a computation in `row` returning `ty`.
    fn bind_all(&mut self, row: &RowShape, bound: Vec<Bound>, last: Raw, ty: &Raw, span: Span) -> Out<Raw> {
        if bound.is_empty() {
            return Ok(last);
        }
        self.effect_prelude(span)?;
        let row_raw = self.shape_raw(row, span)?;
        Ok(bound.into_iter().rev().fold(last, |rest, (name, m, a)| {
            apps(var(BIND, span), [row_raw.clone(), a, ty.clone(), m, lam(&name, rest, span)])
        }))
    }

    /// A proof that label `l`, named `key`, is in row `to`: at its first
    /// occurrence there.
    fn member_proof(&mut self, key: &str, l: &Raw, to: &RowShape, span: Span) -> Out<Raw> {
        self.member_proof_at(key, 0, l, to, span)
    }

    /// A proof that label `l`, named `key`, is in row `to`, at the
    /// occurrence of its name after `skip` others.
    fn member_proof_at(&mut self, key: &str, skip: usize, l: &Raw, to: &RowShape, span: Span) -> Out<Raw> {
        let at = to
            .entries
            .iter()
            .enumerate()
            .filter(|(_, (k, _))| k == key)
            .nth(skip)
            .map(|(i, _)| i)
            .ok_or_else(|| format!("the effect `{key}`, which the row it is performed in does not name"))?;
        let rest = |elab: &mut Self, from: usize| elab.shape_raw(&RowShape { entries: to.entries[from..].to_vec(), tail: to.tail.clone() }, span);
        let mut proof = apps(var("@Member.here", span), [l.clone(), rest(self, at + 1)?]);
        for i in (0..at).rev() {
            proof = apps(var("@Member.there", span), [l.clone(), to.entries[i].1.clone(), rest(self, i + 1)?, proof]);
        }
        Ok(proof)
    }

    /// A proof of `@Sub from to`. See Note [Effectful code as computations].
    fn sub_proof(&mut self, from: &RowShape, to: &RowShape, span: Span) -> Out<Raw> {
        let to_raw = self.shape_raw(to, span)?;
        let mut proof = match &from.tail {
            None => app(var("@Sub.nil", span), to_raw.clone()),
            Some(t) if to.tail.as_ref() == Some(t) => {
                let mut p = app(var("@Sub.refl", span), var(t, span));
                for i in (0..to.entries.len()).rev() {
                    let rest = self.shape_raw(&RowShape { entries: to.entries[i + 1..].to_vec(), tail: to.tail.clone() }, span)?;
                    p = apps(var("@Sub.wk", span), [to.entries[i].1.clone(), var(t, span), rest, p]);
                }
                p
            }
            Some(t) => return Err(format!("a row ending in `{t}` where another row is expected")),
        };
        for i in (0..from.entries.len()).rev() {
            let (key, l) = &from.entries[i];
            let earlier = from.entries[..i].iter().filter(|(k, _)| k == key).count();
            let member = self.member_proof_at(key, earlier, l, to, span)?;
            let rest = self.shape_raw(&RowShape { entries: from.entries[i + 1..].to_vec(), tail: from.tail.clone() }, span)?;
            proof = apps(var("@Sub.cons", span), [l.clone(), rest, to_raw.clone(), member, proof]);
        }
        Ok(proof)
    }

    pub(super) fn fresh(&mut self) -> Name {
        self.fresh += 1;
        format!("%{}", self.fresh).into()
    }

    // ## Computations

    /// Expression `e` in `scope`: a computation in its row when it has one,
    /// else a value.
    pub(super) fn term(&mut self, e: Aol<Expr>, scope: &Scope) -> Out<Raw> {
        match &scope.row {
            Some(_) => self.comp(e, scope),
            None => self.expr(e, scope),
        }
    }

    /// The rows and codomains of the first `params` arrows of the checker's
    /// type for the lambda at `site`, each row empty when pure:
    /// the last row is the body's. Empty when the checker recorded none.
    pub(super) fn arrow_rows(&mut self, site: Aol<Expr>, params: usize, scope: &Scope) -> Out<Vec<(RowShape, Type)>> {
        let checker = self.comp.units[scope.unit].checker;
        let Some(mut t) = checker.expr_ty(site) else { return Ok(Vec::new()) };
        let mut out = Vec::new();
        for _ in 0..params {
            let TypeNode::Arrow(_, cod, eff) = checker.types().node(t) else { return Ok(Vec::new()) };
            out.push((self.row_shape(eff, scope)?, cod));
            t = cod;
        }
        Ok(out)
    }

    /// Expression `e` as a computation in its scope's row.
    fn comp(&mut self, e: Aol<Expr>, scope: &Scope) -> Out<Raw> {
        let row = scope.row.clone().expect("a computation has a row");
        let span = self.expr_span(e);
        let ty = self.type_of(e, scope).ok_or("a computation whose type the checker did not record")?;
        let mut bound = Vec::new();
        let last = match self.step(e, scope, &mut bound)? {
            Step::Value(v) => self.pure_in(&row, ty.clone(), v, span)?,
            Step::Comp(c) => c,
        };
        self.bind_all(&row, bound, last, &ty, span)
    }

    /// The value of `e`, with the computations it needs first appended to
    /// `bound`.
    pub(super) fn value(&mut self, e: Aol<Expr>, scope: &Scope, bound: &mut Vec<Bound>) -> Out<Raw> {
        if !self.effectful(e, scope) {
            return self.expr(e, scope);
        }
        match self.step(e, scope, bound)? {
            Step::Value(v) => Ok(v),
            Step::Comp(c) => {
                let ty = self.type_of(e, scope).ok_or("a computation whose type the checker did not record")?;
                let name = self.fresh();
                bound.push((name.clone(), c, ty));
                Ok(var(&name, self.expr_span(e)))
            }
        }
    }

    fn step(&mut self, e: Aol<Expr>, scope: &Scope, bound: &mut Vec<Bound>) -> Out<Step> {
        if !self.effectful(e, scope) {
            return self.expr(e, scope).map(Step::Value);
        }
        let span = self.expr_span(e);
        if let Some(names) = self.comp.resolved.promotions.get(&e) {
            let value = self.promoted(e, names, scope, span, &mut |elab, x| match x == e {
                true => elab.value_unpromoted(x, scope, bound),
                false => elab.value(x, scope, bound),
            })?;
            return Ok(Step::Value(value));
        }
        self.step_unpromoted(e, scope, bound)
    }

    /// The value of `e`, which the checker promoted to a record, before
    /// the promotion.
    fn value_unpromoted(&mut self, e: Aol<Expr>, scope: &Scope, bound: &mut Vec<Bound>) -> Out<Raw> {
        if !self.effectful(e, scope) {
            return self.expr_unpromoted(e, scope);
        }
        match self.step_unpromoted(e, scope, bound)? {
            Step::Value(v) => Ok(v),
            Step::Comp(c) => {
                let ty = self.type_of(e, scope).ok_or("a computation whose type the checker did not record")?;
                let name = self.fresh();
                bound.push((name.clone(), c, ty));
                Ok(var(&name, self.expr_span(e)))
            }
        }
    }

    fn step_unpromoted(&mut self, e: Aol<Expr>, scope: &Scope, bound: &mut Vec<Bound>) -> Out<Step> {
        let span = self.expr_span(e);
        match self.ast().expr(e) {
            Expr::App(..) => {
                let (head, args) = self.spine(e);
                if self.is_int_cast(head, &args, scope) {
                    let x = self.value(args[0], scope, bound)?;
                    return Ok(Step::Value(app(self.int_cast(e, head, args[0], scope, span)?, x)));
                }
                self.call(head, &args, scope, bound)
            }
            Expr::BinOp { op, lhs, rhs } if op.as_str() == "|>" || op.as_str() == "<|" => {
                let (f, x) = if op.as_str() == "|>" { (*rhs, *lhs) } else { (*lhs, *rhs) };
                if let Some(arms) = self.match_lambda(f) {
                    let scrut = self.value(x, scope, bound)?;
                    return Ok(Step::Comp(self.matching(vec![scrut], arms, None, scope, span)?));
                }
                self.call(f, &[x], scope, bound)
            }
            Expr::Let { binding, body } if self.binder(binding.pat).is_err() => {
                let value = self.value(binding.value, scope, bound)?;
                let value = self.annotate(binding.value, value, scope);
                Ok(Step::Comp(self.destructure(vec![value], vec![binding.pat], *body, scope, span)?))
            }
            Expr::Let { binding, body } => {
                let name = self.binder(binding.pat)?;
                let ann = match binding.sig {
                    Some(t) if !self.written_hole(t) => Some(Box::new(self.type_expr(t, scope)?)),
                    _ => self.type_of(binding.value, scope).map(Box::new),
                };
                let value = self.value(binding.value, scope, bound)?;
                let mut inner = scope.clone();
                let kernel = inner.bind(name);
                self.remember_static(binding.value, &mut inner, scope);
                let body = self.comp(*body, &inner)?;
                Ok(Step::Comp(raw(RawKind::Let(kernel, ann, Box::new(value), Box::new(body)), span)))
            }
            Expr::If { cond, then, alt } => {
                let c = self.value(*cond, scope, bound)?;
                Ok(Step::Comp(raw(RawKind::If(Box::new(c), Box::new(self.comp(*then, scope)?), Box::new(self.comp(*alt, scope)?)), span)))
            }
            Expr::Ascribe { expr, .. } => self.step(*expr, scope, bound),
            Expr::Handle { body, handler: None } => self.step(*body, scope, bound),
            Expr::Handle { body, handler: Some(handler) } => self.handle(e, *body, handler, scope).map(Step::Comp),
            Expr::Tuple(items) if !self.is_type_term(e, scope) => {
                let items = self.ast().slice(*items).to_vec();
                let items: Vec<Raw> = items.iter().map(|t| self.value(*t, scope, bound)).collect::<Out<_>>()?;
                let end = self.unit_value(span)?;
                let tuple = items.into_iter().rev().fold(end, |acc, t| raw(RawKind::Tuple(Box::new(t), Box::new(acc)), span));
                Ok(Step::Value(self.annotate(e, tuple, scope)))
            }
            Expr::Field { record, name } if !matches!(self.ast().expr(*record), Expr::Tuple(_)) => {
                let r = self.value(*record, scope, bound)?;
                Ok(Step::Value(match name.as_str().parse::<usize>() {
                    Ok(i) => raw(RawKind::Fst(Box::new((0..i).fold(r, |acc, _| raw(RawKind::Snd(Box::new(acc)), span)))), span),
                    Err(_) => match self.record_field(*record, &r, *name, scope, span) {
                        Some(projected) => projected?,
                        None => raw(RawKind::Field(Box::new(r), name.as_str().into()), span),
                    },
                }))
            }
            Expr::BinOp { op, lhs, rhs } if op.as_str() != "~" => {
                let l = self.value(*lhs, scope, bound)?;
                let r = self.value(*rhs, scope, bound)?;
                if self.folded_operator(e, *op) {
                    return Ok(Step::Value(raw(RawKind::Operator(op.as_str().into(), vec![l, r]), span)));
                }
                let head = self.global(e, None, *op, scope, span)?;
                Ok(Step::Value(apps(head, [l, r])))
            }
            Expr::UnOp { op, operand } => {
                let x = self.value(*operand, scope, bound)?;
                if self.folded_operator(e, *op) {
                    let name = if op.as_str() == "-" { "neg" } else { op.as_str() };
                    return Ok(Step::Value(raw(RawKind::Operator(name.into(), vec![x]), span)));
                }
                Ok(Step::Value(app(self.global(e, None, *op, scope, span)?, x)))
            }
            // See Note [Names qualified by a module].
            Expr::Variant { ty: Some(m), fields, .. } if self.comp.resolved.struct_lit_names.contains_key(&e) => {
                let name = self.comp.resolved.struct_lit_names[&e];
                self.struct_step(e, Some(*m), name, *fields, scope, span, bound)
            }
            Expr::Variant { module, ty, tag, fields } => {
                let key = self.variant_key(e, *module, *ty, scope)?;
                self.reference(key, scope)?;
                let fields = self.ast().slice(*fields).to_vec();
                let built = self.construct_bare(key, *tag, &fields, scope, span, Some(bound))?;
                Ok(Step::Value(self.annotate(e, built, scope)))
            }
            Expr::StructLit { ty, fields, spread: None } => {
                let name = ty.or_else(|| self.comp.resolved.struct_lit_names.get(&e).copied()).ok_or("a struct literal of no named type")?;
                self.struct_step(e, None, name, *fields, scope, span, bound)
            }
            Expr::Record { fields, extend: None, update: None } if self.comp.resolved.struct_lit_names.contains_key(&e) => {
                let name = self.comp.resolved.struct_lit_names[&e];
                self.struct_step(e, None, name, *fields, scope, span, bound)
            }
            // See Note [Compiler-provided terms as postulates].
            Expr::Array { size } => {
                let n = self.value(*size, scope, bound)?;
                Ok(Step::Value(app(self.array_alloc(span)?, n)))
            }
            _ if self.comp.resolved.tensor_exprs.contains(&e) => self.tensor_literal(e, scope, span, Some(bound)).map(Step::Value),
            Expr::List(items) => self.sequence(e, *items, scope, span, Some(bound)).map(Step::Value),
            Expr::Range { lo, hi } => self.range(e, *lo, *hi, scope, span, Some(bound)).map(Step::Value),
            Expr::Slice { recv, slots } => self.slice(e, *recv, *slots, scope, span, Some(bound)).map(Step::Value),
            Expr::Interp { .. } if self.comp.resolved.interp_quoted.contains(&e) => Err("an interpolated string quoted as code".into()),
            Expr::Interp { default, target, .. } => {
                let chosen = if self.comp.resolved.interp_targets.contains(&e) { *target } else { *default };
                self.step(chosen, scope, bound)
            }
            _ => Err("an effect performed inside an expression of this kind".into()),
        }
    }

    /// Struct literal `e` of type `name`, qualified by `module` when it is
    /// written so, its fields evaluated in order.
    #[allow(clippy::too_many_arguments)]
    fn struct_step(&mut self, e: Aol<Expr>, module: Option<StrId>, name: StrId, fields: utilities::Slice<frontend::FieldInit>, scope: &Scope, span: Span, bound: &mut Vec<Bound>) -> Out<Step> {
        let key = self.type_key(module, name, scope).ok_or_else(|| format!("the type `{name}`, which no module in scope declares"))?;
        self.reference(key, scope)?;
        let fields = self.ast().slice(fields).to_vec();
        let built = self.construct_bare(key, StrId::intern(super::STRUCT_TAG), &fields, scope, span, Some(bound))?;
        Ok(Step::Value(self.annotate(e, built, scope)))
    }

    /// An application's head and its arguments, `&{..}` ones included.
    fn spine(&self, e: Aol<Expr>) -> (Aol<Expr>, Vec<Aol<Expr>>) {
        let mut args = Vec::new();
        let mut head = e;
        while let Expr::App(f, a) = self.ast().expr(head) {
            args.push(*a);
            head = *f;
        }
        args.reverse();
        (head, args)
    }

    /// The arrows of the checker's type for `head`, one per argument of
    /// `args` that is not a `&{..}`: domain, codomain and row.
    fn arrows(&self, head: Aol<Expr>, args: &[Aol<Expr>], scope: &Scope) -> Option<Vec<(Type, Type, Type)>> {
        let checker = self.comp.units[scope.unit].checker;
        let mut t = checker.expr_ty(head)?;
        let mut out = Vec::new();
        for a in args {
            if let Expr::CtxArg(_) = self.ast().expr(*a) {
                continue;
            }
            let TypeNode::Arrow(dom, cod, eff) = checker.types().node(t) else { return None };
            out.push((dom, cod, eff));
            t = cod;
        }
        Some(out)
    }

    /// Whether evaluating `e` in `scope` may perform an effect: it calls a
    /// function whose row is not empty, or handles one. A lambda's body is
    /// not evaluated by the lambda.
    pub(super) fn effectful(&self, e: Aol<Expr>, scope: &Scope) -> bool {
        if scope.row.is_none() {
            return false;
        }
        let checker = self.comp.units[scope.unit].checker;
        let performs = |row: Type| !matches!(checker.types().node(row), TypeNode::RowEmpty);
        let any = |items: &[Aol<Expr>]| items.iter().any(|i| self.effectful(*i, scope));
        match self.ast().expr(e) {
            Expr::App(..) => {
                let (head, args) = self.spine(e);
                if self.is_int_cast(head, &args, scope) {
                    return self.effectful(args[0], scope);
                }
                match self.arrows(head, &args, scope) {
                    Some(arrows) => arrows.iter().any(|(_, _, row)| performs(*row)) || self.effectful(head, scope) || any(&args),
                    None => true,
                }
            }
            Expr::BinOp { op, lhs, rhs } if op.as_str() == "|>" || op.as_str() == "<|" => {
                let (f, x) = if op.as_str() == "|>" { (*rhs, *lhs) } else { (*lhs, *rhs) };
                match self.arrows(f, &[x], scope) {
                    Some(arrows) => arrows.iter().any(|(_, _, row)| performs(*row)) || self.effectful(f, scope) || self.effectful(x, scope),
                    None => true,
                }
            }
            Expr::BinOp { lhs, rhs, .. } => self.effectful(*lhs, scope) || self.effectful(*rhs, scope),
            Expr::UnOp { operand, .. } => self.effectful(*operand, scope),
            Expr::If { cond, then, alt } => any(&[*cond, *then, *alt]),
            Expr::Let { binding, body } => any(&[binding.value, *body]),
            Expr::Ascribe { expr, .. } => self.effectful(*expr, scope),
            Expr::Handle { .. } => true,
            Expr::Tuple(items) => any(self.ast().slice(*items)),
            Expr::Field { record, .. } => self.effectful(*record, scope),
            Expr::Array { size } => self.effectful(*size, scope),
            Expr::List(items) => any(self.ast().slice(*items)),
            Expr::Range { lo, hi } => self.effectful(*lo, scope) || hi.is_some_and(|hi| self.effectful(hi, scope)),
            Expr::Slice { recv, slots } => {
                self.effectful(*recv, scope)
                    || self.ast().slice(*slots).iter().any(|s| match s {
                        SliceSlot::Index(i) => self.effectful(*i, scope),
                        SliceSlot::Range(lo, hi) => any(&[*lo, *hi]),
                        SliceSlot::Full => false,
                    })
            }
            Expr::Interp { .. } if self.comp.resolved.interp_quoted.contains(&e) => false,
            Expr::Interp { default, target, .. } => {
                let chosen = if self.comp.resolved.interp_targets.contains(&e) { *target } else { *default };
                self.effectful(chosen, scope)
            }
            Expr::Variant { fields, .. } | Expr::StructLit { fields, .. } | Expr::Record { fields, .. } => {
                self.ast().slice(*fields).iter().any(|f| match f {
                    frontend::FieldInit::Positional(v) | frontend::FieldInit::Named { value: v, .. } => self.effectful(*v, scope),
                })
            }
            _ => false,
        }
    }

    /// A call of `head` on `args`, each evaluated first, left to right: the
    /// applications whose arrows perform effects are lifted into the
    /// ambient row, and an argument that performs fewer effects than its
    /// parameter allows is coerced to it.
    fn call(&mut self, head: Aol<Expr>, args: &[Aol<Expr>], scope: &Scope, bound: &mut Vec<Bound>) -> Out<Step> {
        let row = scope.row.clone().expect("a call in a computation");
        let span = self.expr_span(head);
        let arrows = self.arrows(head, args, scope).ok_or("a call whose function type the checker did not record")?;
        let mut acc = self.value(head, scope, bound)?;
        let args: Vec<Aol<Expr>> = args.iter().copied().filter(|a| !matches!(self.ast().expr(*a), Expr::CtxArg(_))).collect();
        for (i, (a, (dom, cod, eff))) in args.iter().zip(arrows).enumerate() {
            let v = self.value(*a, scope, bound)?;
            let v = self.argument(v, *a, Some(dom), scope)?;
            let found = self.comp.units[scope.unit].checker.expr_ty(*a);
            let v = self.coerce(v, found, dom, scope, span)?;
            acc = app(acc, v);
            let types = self.comp.units[scope.unit].checker.types();
            if matches!(types.node(eff), TypeNode::RowEmpty) {
                continue;
            }
            let from = self.row_shape(eff, scope)?;
            let cod_ty = self.frontend_type(cod, scope)?;
            let c = self.lift_into(&from, &row, cod_ty.clone(), acc, span)?;
            if i + 1 == args.len() {
                return Ok(Step::Comp(c));
            }
            let name = self.fresh();
            bound.push((name.clone(), c, cod_ty));
            acc = var(&name, span);
        }
        Ok(Step::Value(acc))
    }

    /// Value `v`, of the checker's type `found`, at type `expected`: the
    /// same up to rows, where a function may perform fewer effects than
    /// `expected` allows (Unifier::subsume). Such a function is eta-expanded,
    /// its result lifted.
    fn coerce(&mut self, v: Raw, found: Option<Type>, expected: Type, scope: &Scope, span: Span) -> Out<Raw> {
        let Some(found) = found else { return Ok(v) };
        if !self.rows_differ(found, expected, scope) {
            return Ok(v);
        }
        let types = self.comp.units[scope.unit].checker.types();
        let (TypeNode::Arrow(fd, fc, fe), TypeNode::Arrow(ed, ec, ee)) = (types.node(found), types.node(expected)) else {
            return Err("a value whose effects are subsumed inside another type".into());
        };
        let x = self.fresh();
        let arg = self.coerce(var(&x, span), Some(ed), fd, scope, span)?;
        let result = app(v, arg);
        let from = self.row_shape(fe, scope)?;
        let to = self.row_shape(ee, scope)?;
        let body = if from.is_empty() {
            let result = self.coerce(result, Some(fc), ec, scope, span)?;
            let ty = self.frontend_type(ec, scope)?;
            self.pure_in(&to, ty, result, span)?
        } else if self.rows_differ(fc, ec, scope) {
            return Err("an effectful function whose result's effects are subsumed too".into());
        } else {
            let ty = self.frontend_type(ec, scope)?;
            self.lift_into(&from, &to, ty, result, span)?
        };
        let dom = self.frontend_type(ed, scope)?;
        Ok(raw(RawKind::Lam(x, Some(Box::new(dom)), Box::new(body)), span))
    }

    /// Whether two types the checker relates differ in the rows of their
    /// arrows.
    fn rows_differ(&self, a: Type, b: Type, scope: &Scope) -> bool {
        let types = self.comp.units[scope.unit].checker.types();
        match (types.node(a), types.node(b)) {
            (TypeNode::Arrow(ad, ac, ae), TypeNode::Arrow(bd, bc, be)) => {
                self.row_names(ae, scope) != self.row_names(be, scope) || self.rows_differ(ad, bd, scope) || self.rows_differ(ac, bc, scope)
            }
            (TypeNode::App(af, aa), TypeNode::App(bf, ba)) => self.rows_differ(af, bf, scope) || self.rows_differ(aa, ba, scope),
            (TypeNode::Tuple(x), TypeNode::Tuple(y)) => {
                let (x, y) = (types.items(x), types.items(y));
                x.len() == y.len() && x.iter().zip(&y).any(|(p, q)| self.rows_differ(*p, *q, scope))
            }
            _ => false,
        }
    }

    /// A row's label names, in order, and its tail.
    fn row_names(&self, mut t: Type, scope: &Scope) -> (Vec<String>, Option<frontend::typing::types::VarId>) {
        let types = self.comp.units[scope.unit].checker.types();
        let mut names = Vec::new();
        loop {
            match types.node(t) {
                TypeNode::RowExtend(label, _, rest) => {
                    names.push(match types.node(label) {
                        TypeNode::Con(n) => n.to_string(),
                        TypeNode::Var(id) => format!("'{id}"),
                        _ => String::new(),
                    });
                    t = rest;
                }
                TypeNode::Var(id) => return (names, Some(id)),
                _ => return (names, None),
            }
        }
    }

    // ## Operations

    /// The effect declaration `key` and its unit, when `key` names one.
    fn effect_decl(&self, key: Key) -> Option<(usize, Aol<Expr>, &'a [FieldDecl])> {
        match self.index.get(&key) {
            Some(&(unit, AstItem::Effect { sig, ops, .. }, _)) => Some((unit, *sig, self.ast().slice(*ops))),
            _ => None,
        }
    }

    /// A reference to an operation at `site`, applied to its effect's
    /// arguments and its own fields, the row it is performed in and the
    /// proof that the row holds the effect: `None` when the name is no
    /// operation.
    pub(super) fn operation_use(&mut self, site: Aol<Expr>, module: Option<StrId>, name: StrId, scope: &Scope, span: Span) -> Out<Option<Raw>> {
        let checker = self.comp.units[scope.unit].checker;
        let Some(t) = checker.expr_ty(site) else { return Ok(None) };
        let types = checker.types();
        let TypeNode::Arrow(_, _, row) = types.node(t) else { return Ok(None) };
        let TypeNode::RowExtend(label, args, _) = types.node(row) else { return Ok(None) };
        let TypeNode::Con(effect) = types.node(label) else { return Ok(None) };
        if module.is_some_and(|m| m != effect) {
            return Ok(None);
        }
        let Some(key) = self.effect_key(effect, scope) else { return Ok(None) };
        // A bare name is the module's own definition first, then its own
        // effect's operation, then an imported definition.
        let own = checker.module_name();
        if module.is_none() && key.0 != own && self.homes[scope.unit].values.contains_key(&name) {
            return Ok(None);
        }
        if module.is_none() && matches!(self.index.get(&(own, name)), Some((_, AstItem::Def { .. } | AstItem::Alias { .. }, _))) {
            return Ok(None);
        }
        let Some((_, _, ops)) = self.effect_decl(key) else { return Ok(None) };
        let Some(op) = ops.iter().find(|o| o.name == name).copied() else { return Ok(None) };
        let kname = self.operation(key, name)?;
        let args = match types.node(args) {
            TypeNode::Tuple(items) => types.items(items),
            TypeNode::RowEmpty if self.effect_arity(effect, scope) == 0 => Vec::new(),
            _ => return Err(format!("`{name}` performed on an instance of `{effect}` the checker left open")),
        };
        let mut term = var(&kname, span);
        let mut label_term = var(&self.reference(key, scope)?, span);
        for a in args {
            let a = self.frontend_type(a, scope)?;
            term = app(term, a.clone());
            label_term = app(label_term, a);
        }
        let own: Vec<StrId> = self.own_fields(op.ty).iter().map(|f| f.name).collect();
        let mut found = Vec::new();
        self.walk_solutions(op.ty, t, &own, scope, &mut found, &mut Vec::new());
        for f in own {
            let solved = found.iter().find(|(n, _)| *n == f).map(|(_, t)| *t);
            term = app(term, match solved.map(|t| self.frontend_type(t, scope)) {
                Some(Ok(r)) => r,
                _ => hole(span),
            });
        }
        let row = self.row_shape(row, scope)?;
        self.effect_prelude(span)?;
        let key_name = self.reference(key, scope)?.to_string();
        let proof = self.member_proof(&key_name, &label_term, &row, span)?;
        Ok(Some(apps(term, [self.shape_raw(&row, span)?, proof])))
    }

    /// An operation's own `&` fields.
    fn own_fields(&self, ty: Aol<Expr>) -> Vec<UseField> {
        self.ast().ctx_params.get(ty).map_or_else(Vec::new, |f| self.ast().slice(*f).to_vec())
    }

    /// The scope of effect `key`'s declaration, its parameters bound under
    /// names ending in `tag`, which keeps the parameters of several effects
    /// apart in one telescope: each parameter's name in the kernel and type.
    fn effect_scope(&mut self, key: Key, tag: &str) -> Out<(Scope, Vec<(Name, Raw)>, Vec<Name>)> {
        let (unit, sig, _) = self.effect_decl(key).ok_or("an effect")?;
        let vars = Rc::new(self.comp.units[unit].checker.sig_names(key.1));
        let mut scope = Scope { unit, locals: Vec::new(), owner: key, vars, levels: Default::default(), refined: false, labels: Vec::new(), row: None, statics: Vec::new(), types: Vec::new() };
        let mut params = Vec::new();
        let mut cur = sig;
        let span = self.expr_span(sig);
        let (types, levels) = self.effect_param_levels(key, sig, tag, span)?;
        let mut types = types.into_iter();
        while let Expr::Arrow { binder, from, effect: None, to } = self.ast().expr(cur) {
            let ty = match types.next().flatten() {
                Some(ty) => ty,
                None => self.type_expr(*from, &scope)?,
            };
            let name: Name = format!("{}{tag}", binder.map_or("_".to_string(), |b| b.to_string())).into();
            if let Some(b) = binder {
                scope.locals.push((*b, name.clone()));
            }
            params.push((name, ty));
            cur = *to;
        }
        Ok((scope, params, levels))
    }

    /// The universe of each parameter of effect `key` that takes types at
    /// any level, over level parameters of its own suffixed by `tag`, by the
    /// checker's closed form. See Note [Declared types at every level].
    pub(super) fn effect_param_levels(&mut self, key: Key, sig: Aol<Expr>, tag: &str, span: Span) -> Out<(Vec<Option<Raw>>, Vec<Name>)> {
        let unit = self.index.get(&key).map(|e| e.0).ok_or("an effect")?;
        let Some(closed) = self.comp.units[unit].checker.declared_level(key.1).cloned() else { return Ok((Vec::new(), Vec::new())) };
        let mut types: Vec<Option<Raw>> = Vec::new();
        let mut levels: Vec<Name> = Vec::new();
        let mut cur = sig;
        let mut i = 0;
        while let Expr::Arrow { binder, to, .. } = self.ast().expr(cur) {
            let ty = match closed.params.get(i) {
                Some(ParamLevel::Free { at_most: None }) => {
                    let l: Name = format!("u.{}{tag}", binder.map_or(i.to_string(), |b| b.to_string())).into();
                    levels.push(l.clone());
                    Some(raw(RawKind::Sort(level_above(&l, span)), span))
                }
                Some(ParamLevel::Free { at_most: Some(_) }) => return Err("an effect parameter whose level is bounded".into()),
                Some(ParamLevel::Like(j)) => types.get(*j).cloned().flatten(),
                _ => None,
            };
            types.push(ty);
            cur = *to;
            i += 1;
        }
        Ok((types, levels))
    }

    /// Operation `op` of effect `key` in effect scope `scope`: its own
    /// fields, bound in `scope`, its argument and its result.
    fn operation_parts(&mut self, key: Key, op: StrId, scope: &mut Scope, tag: &str, levels: &mut Vec<Name>) -> Out<(Vec<(Name, Raw)>, Raw, Raw)> {
        let (_, _, ops) = self.effect_decl(key).ok_or("an effect")?;
        let decl = *ops.iter().find(|o| o.name == op).ok_or("an operation")?;
        let mut own = Vec::new();
        for f in self.own_fields(decl.ty) {
            // An operation generic in a type takes it at any level.
            let ty = match self.ast().expr(f.ty) {
                Expr::Var { module: None, name } if name.as_str() == "@Type" => {
                    let level: Name = format!("u.{}{tag}", f.name).into();
                    let ty = raw(RawKind::Sort(level_above(&level, f.span)), f.span);
                    levels.push(level);
                    ty
                }
                _ => self.type_expr(f.ty, scope)?,
            };
            let name: Name = format!("{}{tag}", f.name).into();
            scope.locals.push((f.name, name.clone()));
            own.push((name, ty));
        }
        let Expr::Arrow { from, effect: None, to, .. } = self.ast().expr(decl.ty) else {
            return Err(format!("operation `{op}` of a type other than `Arg -> Res`"));
        };
        let (from, to) = (*from, *to);
        Ok((own, self.type_expr(from, scope)?, self.type_expr(to, scope)?))
    }

    // Rule [Effect-Postulates]
    /// The kernel's name for operation `op` of effect `key`, postulated the
    /// first time. See Note [Effectful code as computations].
    fn operation(&mut self, key: Key, op: StrId) -> Out<Name> {
        let effect = self.require(key)?;
        let name: Name = format!("{effect}.{op}").into();
        if self.items.defines(&name) {
            return Ok(name);
        }
        let span = self.index.get(&key).map_or(Span::at(0), |e| e.2);
        let (mut scope, params, mut levels) = self.effect_scope(key, "")?;
        let (own, arg, res) = self.operation_parts(key, op, &mut scope, "", &mut levels)?;
        self.effect_prelude(span)?;
        let label = apps(var(&effect, span), params.iter().map(|(n, _)| var(n, span)));
        let member = apps(var(MEMBER, span), [label, var("r'", span)]);
        let comp = apps(var(COMP, span), [var("r'", span), res]);
        let ty = pi("_", member, pi("_", arg, comp, span), span);
        let ty = pi("r'", var(ROW, span), ty, span);
        let ty = params.into_iter().chain(own).rev().fold(ty, |cod, (n, dom)| pi(&n, dom, cod, span));
        let level_params = levels.into_iter().map(|l| (l, span)).collect();
        let item = Item { name: name.clone(), span, level_params, ty, body: ItemBody::Axiom };
        self.emit(item).map_err(|d| format!("the kernel refuses operation `{op}`: {}", d.root().msg))?;
        Ok(name)
    }

    // ## Handlers

    /// `do body is k | clauses`, a computation in the scope's row, which
    /// is empty in pure code, where the handler is its value.
    pub(super) fn handle(&mut self, site: Aol<Expr>, body: Aol<Expr>, handler: &Handler, scope: &Scope) -> Out<Raw> {
        let span = self.expr_span(site);
        let checker = self.comp.units[scope.unit].checker;
        let Handled { effects, clauses: owners, ops: clause_ops } = checker.handled(site).ok_or("a handler the checker did not record")?;
        let row = scope.row.as_deref().cloned().unwrap_or_default();
        let a = self.type_of(body, scope).ok_or("a handled body whose type the checker did not record")?;
        let b = self.type_of(site, scope).ok_or("a handler whose type the checker did not record")?;

        let mut keyed = Vec::new();
        for (effect, args) in effects {
            let key = self.effect_key(effect, scope).ok_or_else(|| format!("the effect `{effect}`, which no module in scope declares"))?;
            if self.effect_decl(key).is_none() {
                return Err(format!("a handler of `{effect}`, which is not a declared effect"));
            }
            let types = checker.types();
            let args = match types.node(args) {
                TypeNode::Tuple(items) => types.items(items),
                _ => Vec::new(),
            };
            let args = args.into_iter().map(|t| self.frontend_type(t, scope)).collect::<Out<Vec<_>>>()?;
            keyed.push((key, args));
        }
        keyed.sort_by_key(|(k, _)| Self::kernel_name(*k));
        let clauses = self.ast().slice(handler.clauses).to_vec();
        if clauses.len() != owners.len() {
            return Err("a handler clause of an operation the checker did not place".into());
        }
        let handler_name = self.handler(&keyed.iter().map(|(k, _)| *k).collect::<Vec<_>>(), span)?;

        let mut term = var(&handler_name, span);
        let mut body_row = RowShape { entries: Vec::new(), tail: row.tail.clone() };
        for (key, args) in &keyed {
            let label = apps(var(&self.reference(*key, scope)?, span), args.iter().cloned());
            body_row.entries.push((self.reference(*key, scope)?.to_string(), label));
            term = apps(term, args.iter().cloned());
        }
        body_row.entries.extend(row.entries.iter().cloned());
        let row_raw = self.shape_raw(&row, span)?;
        term = apps(term, [row_raw, a.clone(), b.clone()]);

        let mut inner = scope.clone();
        inner.row = (!row.is_empty()).then(|| Rc::new(row.clone()));
        let ret = match handler.value {
            Some((x, value)) => {
                let mut arm = inner.clone();
                let x = arm.bind(x);
                lam(&x, self.lambda_body(&x, value, &arm, span)?, span)
            }
            None => {
                let x = self.fresh();
                lam(&x, self.pure_in(&row, a.clone(), var(&x, span), span)?, span)
            }
        };
        term = app(term, ret);
        for (key, args) in &keyed {
            let (_, _, ops) = self.effect_decl(*key).expect("a declared effect");
            for decl in ops.to_vec() {
                let op = decl.name;
                let own: Vec<StrId> = self.own_fields(decl.ty).iter().map(|f| f.name).collect();
                let mut given = clauses.iter().zip(&owners).enumerate().filter(|(_, (c, owner))| c.op == op && **owner == key.1);
                let (at, clause) = match (given.next(), given.next()) {
                    (Some((at, (clause, _))), None) => (at, clause),
                    (None, _) => {
                        let method = self.forward(*key, args, op, own.len(), &row, &b, span)?;
                        term = app(term, method);
                        continue;
                    }
                    (Some(_), Some(_)) => return Err(format!("a handler with two clauses for `{op}`")),
                };
                let mut arm = inner.clone();
                let owns = self.clause_own_types(decl.ty, &own, clause_ops.get(at).copied().flatten(), &mut arm, scope);
                let x = arm.bind(clause.arg);
                let k = arm.bind(handler.continuation);
                let method = lam(&x, lam(&k, self.term(clause.body, &arm)?, span), span);
                term = app(term, owns.iter().rev().fold(method, |m, n| lam(n, m, span)));
            }
        }
        let handled_ops = |k: Key| self.effect_decl(k).map_or(Vec::new(), |d| d.2.iter().map(|o| o.name).collect::<Vec<_>>());
        if clauses.iter().zip(&owners).any(|(c, owner)| !keyed.iter().any(|(k, _)| k.1 == *owner && handled_ops(*k).contains(&c.op))) {
            return Err("a handler with a clause for an operation it does not handle".into());
        }
        let mut body_scope = scope.clone();
        body_scope.row = Some(Rc::new(body_row));
        Ok(app(term, self.comp(body, &body_scope)?))
    }

    /// The binders of a handler clause for the own types `own` of the
    /// operation declared as `ty`, which the clause sees at `seen`: each one
    /// the checker made a rigid type there is that type in `arm`.
    /// See Note [A clause's own types].
    fn clause_own_types(&mut self, ty: Aol<Expr>, own: &[StrId], seen: Option<Type>, arm: &mut Scope, scope: &Scope) -> Vec<Name> {
        let mut found = Vec::new();
        if let Some(t) = seen {
            self.walk_solutions(ty, t, own, scope, &mut found, &mut Vec::new());
        }
        let types = self.comp.units[scope.unit].checker.types();
        own.iter()
            .map(|f| {
                let name = self.fresh();
                if let Some(TypeNode::Con(rigid)) = found.iter().find(|(n, _)| n == f).map(|(_, t)| types.node(*t)) {
                    arm.locals.push((rigid, name.clone()));
                }
                name
            })
            .collect()
    }

    /// The method of an operation a handler has no clause for: it performs
    /// the operation again, in the handler's own `row`, and resumes with
    /// what that gives. A handler leaves such operations to an outer one.
    #[allow(clippy::too_many_arguments)]
    fn forward(&mut self, key: Key, args: &[Raw], op: StrId, own: usize, row: &RowShape, b: &Raw, span: Span) -> Out<Raw> {
        let effect = self.require(key)?;
        let name = self.operation(key, op)?;
        let label = apps(var(&effect, span), args.iter().cloned());
        let proof = self.member_proof(&effect, &label, row, span)
            .map_err(|_| format!("a handler that leaves `{op}` to a row without `{}`", key.1))?;
        let owns: Vec<Name> = (0..own).map(|_| self.fresh()).collect();
        let (x, k) = (self.fresh(), self.fresh());
        let row_raw = self.shape_raw(row, span)?;
        let performed = apps(var(&name, span), args.iter().cloned().chain(owns.iter().map(|n| var(n, span))).chain([row_raw.clone(), proof, var(&x, span)]));
        let resumed = apps(var(BIND, span), [row_raw, hole(span), b.clone(), performed, var(&k, span)]);
        let method = lam(&x, lam(&k, resumed, span), span);
        Ok(owns.iter().rev().fold(method, |m, n| lam(n, m, span)))
    }

    /// `body`, the body of a lambda on `x` (the kernel's name), which may
    /// be a match on `x`.
    fn lambda_body(&mut self, x: &Name, body: Aol<Expr>, scope: &Scope, span: Span) -> Out<Raw> {
        if let Expr::Match { scrut, arms, .. } = self.ast().expr(body) {
            let on_x = matches!(self.ast().expr(*scrut), Expr::Var { module: None, name } if scope.local(*name) == Some(x));
            if on_x && !self.ast().slice(*arms).is_empty() {
                return self.matching(vec![var(x, span)], *arms, None, scope, span);
            }
            return Err("a match on a value other than the lambda's parameter".into());
        }
        self.term(body, scope)
    }

    // Rule [Effect-Postulates]
    /// The postulated handler of the effects `keys`, sorted. See Note
    /// [Effectful code as computations].
    fn handler(&mut self, keys: &[Key], span: Span) -> Out<Name> {
        let name: Name = format!("@handle {}", keys.iter().map(|k| Self::kernel_name(*k).to_string()).collect::<Vec<_>>().join(" ")).into();
        if self.items.defines(&name) {
            return Ok(name);
        }
        self.effect_prelude(span)?;
        let comp = |r: Raw, a: Raw| apps(var(COMP, span), [r, a]);
        let (r, a, b) = (var("r'", span), var("a'", span), var("b'", span));
        let mut telescope: Vec<(Name, Raw)> = Vec::new();
        let mut methods: Vec<Raw> = Vec::new();
        let mut handled = r.clone();
        let mut labels = Vec::new();
        let mut level_params: Vec<(Name, Span)> = Vec::new();
        for (i, key) in keys.iter().enumerate() {
            let tag = format!("'{i}");
            let effect = self.require(*key)?;
            let (scope, params, levels) = self.effect_scope(*key, &tag)?;
            level_params.extend(levels.into_iter().map(|l| (l, span)));
            labels.push(apps(var(&effect, span), params.iter().map(|(n, _)| var(n, span))));
            telescope.extend(params);
            let (_, _, ops) = self.effect_decl(*key).expect("a declared effect");
            for op in ops.iter().map(|o| o.name).collect::<Vec<_>>() {
                let mut op_scope = scope.clone();
                let mut own_levels = Vec::new();
                let (own, arg, res) = self.operation_parts(*key, op, &mut op_scope, &format!("'{i}'{op}"), &mut own_levels)?;
                level_params.extend(own_levels.into_iter().map(|l| (l, span)));
                let resume = pi("_", res, comp(r.clone(), b.clone()), span);
                let method = pi("_", arg, pi("_", resume, comp(r.clone(), b.clone()), span), span);
                methods.push(own.into_iter().rev().fold(method, |cod, (n, dom)| pi(&n, dom, cod, span)));
            }
        }
        for l in labels.into_iter().rev() {
            handled = apps(var("@Row.Extend", span), [l, handled]);
        }
        let mut ty = pi("_", comp(handled, a.clone()), comp(r.clone(), b.clone()), span);
        for m in methods.into_iter().rev() {
            ty = pi("_", m, ty, span);
        }
        ty = pi("_", pi("_", a, comp(r, b.clone()), span), ty, span);
        let any = |l: &str| raw(RawKind::Sort(level_above(l, span)), span);
        ty = pi("r'", var(ROW, span), pi("a'", any("u.a'"), pi("b'", any("u.b'"), ty, span), span), span);
        ty = telescope.into_iter().rev().fold(ty, |cod, (n, dom)| pi(&n, dom, cod, span));
        level_params.extend(["u.a'", "u.b'"].map(|l| (Name::from(l), span)));
        let item = Item { name: name.clone(), span, level_params, ty, body: ItemBody::Axiom };
        self.emit(item).map_err(|d| format!("the kernel refuses the handler `{name}`: {}", d.root().msg))?;
        Ok(name)
    }
}
