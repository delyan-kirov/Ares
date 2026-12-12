//! Matches the kernel's match does not take apart in one step: nested
//! patterns, literals and ranges, tuples, sequences, guards, several
//! alternatives and several arguments, compiled to nested kernel matches
//! and `if`s.
//! See Note [Matches compiled to case trees].
//!
//! Entry point: [`Elab::matching`].

use frontend::{Arm, Expr, FieldPat, Pattern, Type, TypeNode};
use utilities::{Aol, Span, StrId};

use super::records::{project, RecShape};
use super::{app, raw, var, Elab, Key, Out, Scope, STRUCT_TAG};
use crate::syntax::{Primitive, Raw, RawArm, RawConstructor, RawKind, RawPattern};
use crate::term::Name;

// Note [Matches compiled to case trees]
//
// The kernel's match takes apart one value by its constructors, each field
// bound to a variable. See Note [Matches lower to the recursor]. The
// frontend's arms are richer: patterns nest, test literals and ranges, take
// tuples and sequences apart, carry guards, list alternatives
// (`| p | q => e`) and match several arguments at once (`\ | p, q => e`).
// Such a match is compiled to a case tree the way OCaml and GHC compile
// theirs, from a clause matrix (Maranget, "Compiling pattern matching to
// good decision trees", 2008): one row per alternative, one column per value
// being matched, each value a variable.
//
// - A column some row takes apart as a tuple is replaced by one column per
//   component, `x.0`, `x.1`, .. .
// - When the first row matches anything in every column, its body is the
//   tree; with a guard, `if guard => body else` the tree of the rows after
//   it. Its variables name the values their columns stand for.
// - Otherwise the first column the first row tests decides. A constructor
//   column is one kernel match on that value, with an arm per constructor
//   the column names, its fields fresh variables and new columns, and a
//   catch-all arm for the rows that match anything when some constructor is
//   not named. Matching nested values as variables keeps the kernel's index
//   refinement for each of them.
// - A literal or range column is `if` the test of the first row's literal
//   holds, with the rows that may still match on each side.
// - A sequence piece `[p1, .., pk]` is `k` steps of its `@ISeqView`, each a
//   `SeqView.More.{ pi, rest }` pattern on the view of what is left, as the
//   desugarer unfolds it. A column some row views is `let v = view x`, and
//   `v` a new column for the rows that view `x` that way.
// - A string piece of a `++` pattern, `"GET " ++ path`, is the piece of its
//   bytes through the string's `@ISeqView` (`@ISeqViewBack` behind the
//   hole), each byte an `@Int` literal, which the checker records as it
//   records a sequence piece's view. The desugarer strips the prefix in one
//   runtime step instead; the two agree because the string's view yields
//   its bytes in order. A whole string tested in a column that string
//   pieces view, `"quit"` beside `"quit" ++ more`, is the piece of its
//   bytes with nothing left, so the column is one view.
//
// A literal is tested by the prelude's `==` and `<=` on `@Nat` and `@Int`,
// and by a postulated comparison on another machine type: the kernel learns
// nothing from such a test but which branch it takes, as the frontend does
// not either. The tree may repeat a row's body on several paths; each copy
// is checked on its own path. A path the frontend's exhaustiveness check
// covers through a fact the tree does not show leaves no row, and the
// definition is named as not checked.

/// A pattern, read for the match compiler.
#[derive(Clone)]
enum Pat {
    /// Matches anything, binding it to the name if there is one.
    Any(Option<StrId>),
    /// Constructor `tag` of `key`, a pattern for each of its fields, its
    /// `&` fields first.
    Ctor { key: Key, tag: StrId, fields: Vec<Pat> },
    Tuple(Vec<Pat>),
    /// A record of `labels` (sorted, open when it has a row variable), a
    /// pattern for some of its fields by position, and the name `..rest`
    /// binds the others to, with the record type of what they leave.
    Record { labels: Vec<StrId>, open: bool, fields: Vec<(usize, Pat)>, rest: Option<(StrId, RecShape)> },
    Test(Test),
    /// `inner`, with `name` bound to the record of the fields of `shape`
    /// projected off the value: the `..rest` of a struct pattern.
    Rest { name: StrId, shape: RecShape, inner: Box<Pat> },
    /// `inner` matched against `f` applied to the value: a step of a
    /// sequence view, from the `back` for `@ISeqViewBack`. `id` tells
    /// views apart.
    View { id: String, f: Raw, back: bool, inner: Box<Pat> },
}

/// A literal or range test, at the type it is tested at.
#[derive(Clone, PartialEq)]
struct Test {
    scalar: Scalar,
    kind: TestKind,
}

#[derive(Clone, Copy, PartialEq)]
enum Scalar {
    Nat,
    Int,
    Machine(&'static str),
}

#[derive(Clone, PartialEq)]
enum TestKind {
    Eq(Lit),
    Range(Lit, Option<Lit>),
}

#[derive(Clone, PartialEq)]
enum Lit {
    Int(i64),
    Real(f64),
    Str(StrId),
}

/// One alternative of an arm: a pattern per column, the variables bound so
/// far to the values they name, its guard and its body.
#[derive(Clone)]
struct Row {
    pats: Vec<Pat>,
    binds: Vec<(StrId, Raw)>,
    guard: Option<Aol<Expr>>,
    body: Aol<Expr>,
}

impl<'a> Elab<'_, 'a, '_> {
    /// A match of `scrut` (or, for a match on several arguments, of each
    /// value in `scruts`) by `arms`: the kernel's match when each arm is one
    /// constructor whose fields are variables, else a case tree. `site`,
    /// when there is one, is the match as a function, `\ | arms`. See Note
    /// [Matches compiled to case trees].
    pub(super) fn matching(&mut self, scruts: Vec<Raw>, arms: utilities::Slice<Arm>, site: Option<Aol<Expr>>, scope: &Scope, span: Span) -> Out<Raw> {
        if scruts.len() == 1 && self.ast().slice(arms).iter().all(|a| self.simple_arm(a)) {
            let arms = self.arms(arms, scope)?;
            let scrut = scruts.into_iter().next().expect("one value");
            if let Some(generalised) = site.map(|f| self.generalised(f, &scrut, &arms, scope, span)).transpose()?.flatten() {
                return Ok(generalised);
            }
            return Ok(raw(RawKind::Match(Box::new(scrut), arms), span));
        }
        let arity = scruts.len();
        let mut rows = Vec::new();
        for arm in self.ast().slice(arms).to_vec() {
            for &alt in self.ast().slice(arm.patterns).iter() {
                let pat = self.read_pattern(alt, scope)?;
                let pats = match pat {
                    Pat::Tuple(cols) if arity > 1 && cols.len() == arity => cols,
                    p if arity == 1 => vec![p],
                    _ => return Err("an arm whose patterns do not match the arguments".into()),
                };
                rows.push(Row { pats, binds: Vec::new(), guard: arm.guard, body: arm.body });
            }
        }
        // Each value matched is a variable, so a match on it refines it.
        let mut lets = Vec::new();
        let occs: Vec<Raw> = scruts
            .into_iter()
            .map(|s| match &s.kind {
                RawKind::Var(_, args) if args.is_empty() => s,
                _ => {
                    let name = self.fresh();
                    lets.push((name.clone(), s));
                    var(&name, span)
                }
            })
            .collect();
        let tree = self.case_tree(occs, rows, scope, span)?;
        Ok(lets.into_iter().rev().fold(tree, |b, (n, v)| raw(RawKind::Let(n, None, Box::new(v), Box::new(b)), span)))
    }

    /// Whether the kernel's match takes `arm` as it is: one constructor or
    /// catch-all, its fields variables, and no guard.
    fn simple_arm(&self, arm: &Arm) -> bool {
        let [pat] = self.ast().slice(arm.patterns) else { return false };
        if arm.guard.is_some() {
            return false;
        }
        match self.ast().pat(*pat) {
            Pattern::Wild | Pattern::Var(_) => true,
            Pattern::Variant { .. } if self.comp.resolved.qualified_struct_pats.contains(pat) => false,
            Pattern::Variant { ty: Some(_), fields, .. } => self.ast().slice(*fields).iter().all(|f| match f {
                FieldPat::Shorthand(_) => true,
                FieldPat::Named { pat, .. } | FieldPat::Positional(pat) => matches!(self.ast().pat(*pat), Pattern::Var(_) | Pattern::Wild),
            }),
            _ => false,
        }
    }

    fn read_pattern(&mut self, p: Aol<Pattern>, scope: &Scope) -> Out<Pat> {
        let resolved = self.comp.resolved;
        match self.ast().pat(p) {
            Pattern::Wild => Ok(Pat::Any(None)),
            Pattern::Var(x) => Ok(Pat::Any(Some(*x))),
            Pattern::Int(_) | Pattern::Real(_) | Pattern::Str(_) | Pattern::Range { .. } if resolved.literal_pattern_hooks.contains_key(&p) => {
                Err("a literal pattern built through an interface".into())
            }
            Pattern::Int(_) | Pattern::Real(_) | Pattern::Str(_) => {
                let scalar = self.scalar(p, scope)?;
                Ok(Pat::Test(Test { scalar, kind: TestKind::Eq(self.literal(p)?) }))
            }
            Pattern::Range { lo, hi } => {
                let scalar = self.scalar(p, scope)?;
                let lo = self.literal(*lo)?;
                let hi = hi.map(|h| self.literal(h)).transpose()?;
                Ok(Pat::Test(Test { scalar, kind: TestKind::Range(lo, hi) }))
            }
            Pattern::Tuple(items) => {
                let items = self.ast().slice(*items).to_vec();
                Ok(Pat::Tuple(items.into_iter().map(|q| self.read_pattern(q, scope)).collect::<Out<_>>()?))
            }
            Pattern::Struct { ty, fields } => {
                let key = self.type_key(None, *ty, scope).ok_or_else(|| format!("the type `{ty}`, which no module in scope declares"))?;
                self.constructor_pattern(key, StrId::intern(STRUCT_TAG), *fields, scope)
            }
            // See Note [Names qualified by a module].
            Pattern::Variant { ty: Some(m), tag, fields, .. } if resolved.qualified_struct_pats.contains(&p) => {
                let key = self.type_key(Some(*m), *tag, scope).ok_or_else(|| format!("the type `{m}.{tag}`, which no module in scope declares"))?;
                self.constructor_pattern(key, StrId::intern(STRUCT_TAG), *fields, scope)
            }
            Pattern::Variant { module, ty, tag, fields } => {
                let checker = self.comp.units[scope.unit].checker;
                let ty = ty.or_else(|| checker.variant_pattern_union(p)).ok_or("a constructor pattern whose type is left to the context")?;
                let key = self.type_key(*module, ty, scope).ok_or_else(|| format!("the type `{ty}`, which no module in scope declares"))?;
                self.constructor_pattern(key, *tag, *fields, scope)
            }
            Pattern::Record { fields, rest } => self.record_pattern(p, *fields, *rest, scope),
            Pattern::List(_) | Pattern::Concat { .. } if resolved.tensor_patterns.contains_key(&p) => Err("a tensor pattern".into()),
            Pattern::List(_) => self.sequence_piece(p, false, None, scope),
            // `pre ++ mid ++ suf` nests as the desugarer nests it: the back
            // pieces around `mid` from the last inward, then the front ones.
            Pattern::Concat { pre, mid, suf } => {
                let (pre, mid, suf) = (self.ast().slice(*pre).to_vec(), *mid, self.ast().slice(*suf).to_vec());
                let mut inner = mid.map(|m| self.read_pattern(m, scope)).transpose()?;
                for piece in suf {
                    let rest = inner.take().ok_or("a back piece of a `++` pattern with nothing inside it")?;
                    inner = Some(self.sequence_piece(piece, true, Some(rest), scope)?);
                }
                for piece in pre.into_iter().rev() {
                    inner = Some(self.sequence_piece(piece, false, inner, scope)?);
                }
                inner.ok_or_else(|| "a `++` pattern with no piece".into())
            }
            Pattern::MetaE(_) => Err("a pattern a splice produces".into()),
        }
    }

    /// Record pattern `p`, `{ .x = q, ..rest }`: a record's fields by
    /// position, or a struct's when the checker matched a struct with it.
    fn record_pattern(&mut self, p: Aol<Pattern>, fields: utilities::Slice<FieldPat>, rest: Option<Aol<Pattern>>, scope: &Scope) -> Out<Pat> {
        let checker = self.comp.units[scope.unit].checker;
        let t = checker.literal_pattern_ty(p).ok_or("a record pattern the checker did not type")?;
        let rest_name = match rest.map(|r| self.ast().pat(r)) {
            None | Some(Pattern::Wild) => None,
            Some(Pattern::Var(x)) => Some(*x),
            Some(_) => return Err("a record pattern whose rest is taken apart".into()),
        };
        if let Some(key) = self.struct_key_of(t, scope) {
            let pat = self.constructor_pattern(key, StrId::intern(STRUCT_TAG), fields, scope)?;
            let (Some(name), Some(r)) = (rest_name, rest) else { return Ok(pat) };
            let rt = checker.literal_pattern_ty(r).ok_or("the rest of a struct pattern the checker did not type")?;
            let shape = self.record_of(rt, scope).ok_or("the rest of a struct pattern that is not a record")??;
            if shape.tail.is_some() {
                return Err("the rest of a struct pattern left open".into());
            }
            return Ok(Pat::Rest { name, shape, inner: Box::new(pat) });
        }
        let shape = self.record_of(t, scope).ok_or("a record pattern on a value that is not a record")??;
        let labels: Vec<StrId> = shape.fields.iter().map(|(l, _)| *l).collect();
        let mut taken: Vec<(usize, Pat)> = Vec::new();
        for f in self.ast().slice(fields).to_vec() {
            let (name, pat) = match f {
                FieldPat::Named { name, pat } => (name, self.read_pattern(pat, scope)?),
                FieldPat::Shorthand(name) => (name, Pat::Any(Some(name))),
                FieldPat::Positional(_) => return Err("a record pattern with a positional field".into()),
            };
            let k = taken.iter().filter(|(i, _)| labels[*i] == name).count();
            let i = labels.iter().enumerate().filter(|(_, l)| **l == name).nth(k).map(|(i, _)| i).ok_or("a field the record lacks")?;
            taken.push((i, pat));
        }
        let rest = rest_name.map(|x| {
            let left = shape.fields.iter().enumerate().filter(|(i, _)| !taken.iter().any(|(j, _)| j == i)).map(|(_, f)| f.clone()).collect();
            (x, RecShape { fields: left, tail: shape.tail.clone() })
        });
        Ok(Pat::Record { labels, open: shape.tail.is_some(), fields: taken, rest })
    }

    /// Column `c`, which some row takes apart as a record, replaced by one
    /// column per field; `..rest` binds the record of the fields a row does
    /// not name.
    fn expand_record(&mut self, occs: &mut Vec<Raw>, rows: &mut [Row], c: usize, span: Span) -> Out<()> {
        let (labels, open) = rows
            .iter()
            .find_map(|r| match &r.pats[c] {
                Pat::Record { labels, open, .. } => Some((labels.clone(), *open)),
                _ => None,
            })
            .expect("a record column");
        let n = labels.len();
        let occ = occs[c].clone();
        for row in rows.iter_mut() {
            let mut cols = vec![Pat::Any(None); n];
            match std::mem::replace(&mut row.pats[c], Pat::Any(None)) {
                Pat::Record { labels: l, fields, rest, .. } => {
                    if l != labels {
                        return Err("record patterns on records of different fields".into());
                    }
                    let named: Vec<usize> = fields.iter().map(|(i, _)| *i).collect();
                    for (i, p) in fields {
                        cols[i] = p;
                    }
                    if let Some((x, shape)) = rest {
                        let values = (0..n).filter(|i| !named.contains(i)).map(|i| project(occ.clone(), i, span)).collect();
                        let tail = open.then(|| (0..n).fold(occ.clone(), |acc, _| raw(RawKind::Snd(Box::new(acc)), span)));
                        let built = self.build_record(&shape, values, tail, span)?;
                        row.binds.push((x, built));
                    }
                }
                Pat::Any(_) => {}
                _ => return Err("a record pattern beside a pattern of another kind".into()),
            }
            row.pats.splice(c..=c, cols);
        }
        occs.splice(c..=c, (0..n).map(|i| project(occ.clone(), i, span)));
        Ok(())
    }

    /// The values `scruts` bound by the patterns `pats`, one each, around
    /// `body`: a binder that takes its value apart.
    pub(super) fn destructure(&mut self, scruts: Vec<Raw>, pats: Vec<Aol<Pattern>>, body: Aol<Expr>, scope: &Scope, span: Span) -> Out<Raw> {
        let mut lets = Vec::new();
        let mut occs = Vec::new();
        for s in scruts {
            match &s.kind {
                RawKind::Var(_, args) if args.is_empty() => occs.push(s),
                _ => {
                    let name = self.fresh();
                    lets.push((name.clone(), s));
                    occs.push(var(&name, span));
                }
            }
        }
        let pats = pats.into_iter().map(|p| self.read_pattern(p, scope)).collect::<Out<Vec<_>>>()?;
        let row = Row { pats, binds: Vec::new(), guard: None, body };
        let tree = self.case_tree(occs, vec![row], scope, span)?;
        Ok(lets.into_iter().rev().fold(tree, |b, (n, v)| raw(RawKind::Let(n, None, Box::new(v), Box::new(b)), span)))
    }

    /// `key.tag.{ fields }`, a pattern for each field, `_` for the ones
    /// not written.
    fn constructor_pattern(&mut self, key: Key, tag: StrId, fields: utilities::Slice<FieldPat>, scope: &Scope) -> Out<Pat> {
        if key.1.as_str() == "Bool" {
            self.ensure_bool();
        }
        self.reference(key, scope)?;
        let data = self.data.get(&key).ok_or_else(|| format!("`{}` is not a declared type", key.1))?;
        let (_, ctx_count, payload) =
            data.variants.iter().find(|(t, ..)| *t == tag).cloned().ok_or_else(|| format!("`{}` has no constructor `{tag}`", key.1))?;
        let mut slots = vec![Pat::Any(None); ctx_count + payload.len()];
        let position = |name: StrId| payload.iter().position(|n| *n == Some(name)).ok_or("a field the constructor lacks");
        for (i, f) in self.ast().slice(fields).to_vec().into_iter().enumerate() {
            let (slot, pat) = match f {
                FieldPat::Positional(q) => (ctx_count + i, self.read_pattern(q, scope)?),
                FieldPat::Named { name, pat } => (ctx_count + position(name)?, self.read_pattern(pat, scope)?),
                FieldPat::Shorthand(name) => (ctx_count + position(name)?, Pat::Any(Some(name))),
            };
            *slots.get_mut(slot).ok_or("more fields than the constructor has")? = pat;
        }
        Ok(Pat::Ctor { key, tag, fields: slots })
    }

    /// Piece `[p1, .., pk]` of a sequence pattern, matched from the front
    /// (or the `back`) by its `@ISeqView` (`@ISeqViewBack`): `k` steps of
    /// the view, each `SeqView.More.{ pi, .. }`, then `rest`, or the
    /// view's `SeqView.Empty` when nothing may be left. A string piece is
    /// the piece of its bytes, each an `@Int` the string's view yields.
    fn sequence_piece(&mut self, piece: Aol<Pattern>, back: bool, rest: Option<Pat>, scope: &Scope) -> Out<Pat> {
        let mut elems = match self.ast().pat(piece) {
            Pattern::List(elems) => {
                let elems = self.ast().slice(*elems).to_vec();
                elems.into_iter().map(|e| self.read_pattern(e, scope)).collect::<Out<Vec<_>>>()?
            }
            Pattern::Str(s) => byte_tests(*s),
            _ => return Err("a piece of a `++` pattern that is neither a sequence nor a string".into()),
        };
        let hook = self.comp.resolved.sequence_pattern_hooks.get(&piece).cloned().ok_or("a sequence pattern with no view resolved")?;
        let span = self.ast().pat_span(piece).unwrap_or(Span::at(0));
        let viewed = self.comp.units[scope.unit].checker.literal_pattern_ty(piece);
        let f = self.hook_field(&hook, viewed, true, scope, span)?;
        let id = format!("{:?}.{}", hook.ctx, hook.field);
        if back {
            elems.reverse();
        }
        self.view_steps(id, f, back, elems, rest, scope)
    }

    /// `elems` taken off a sequence one step of the view `f` each, then
    /// `rest`, or `SeqView.Empty` when nothing may be left.
    fn view_steps(&mut self, id: String, f: Raw, back: bool, elems: Vec<Pat>, rest: Option<Pat>, scope: &Scope) -> Out<Pat> {
        let key = (StrId::intern(super::CORE), StrId::intern("SeqView"));
        self.reference(key, scope)?;
        let data = self.data.get(&key).ok_or("`SeqView` is not a declared type")?;
        let ctx_of = |tag: &str| data.variants.iter().find(|(t, ..)| t.as_str() == tag).map(|(_, c, _)| *c);
        let (Some(more_ctx), Some(empty_ctx)) = (ctx_of("More"), ctx_of("Empty")) else {
            return Err("a `SeqView` without `More` and `Empty`".into());
        };
        let step = |inner: Pat| Pat::View { id: id.clone(), f: f.clone(), back, inner: Box::new(inner) };
        let mut acc = match rest {
            Some(r) => r,
            None => step(Pat::Ctor { key, tag: StrId::intern("Empty"), fields: vec![Pat::Any(None); empty_ctx] }),
        };
        for e in elems.into_iter().rev() {
            let mut fields = vec![Pat::Any(None); more_ctx];
            fields.extend([e, acc]);
            acc = step(Pat::Ctor { key, tag: StrId::intern("More"), fields });
        }
        Ok(acc)
    }

    /// A column some rows test against a whole string and others view by a
    /// string piece: each whole string is read as the piece of its bytes
    /// with nothing left, through the same view, so the column is one view.
    fn strings_as_views(&mut self, rows: &mut [Row], scope: &Scope) -> Out<()> {
        let width = rows.first().map_or(0, |r| r.pats.len());
        for c in 0..width {
            let view = rows.iter().find_map(|r| match &r.pats[c] {
                Pat::View { id, f, back, .. } => Some((id.clone(), f.clone(), *back)),
                _ => None,
            });
            let Some((id, f, back)) = view else { continue };
            for row in rows.iter_mut() {
                let Pat::Test(Test { kind: TestKind::Eq(Lit::Str(s)), .. }) = &row.pats[c] else { continue };
                let mut bytes = byte_tests(*s);
                if back {
                    bytes.reverse();
                }
                row.pats[c] = self.view_steps(id.clone(), f.clone(), back, bytes, None, scope)?;
            }
        }
        Ok(())
    }

    /// The type literal or range pattern `p` is tested at.
    fn scalar(&self, p: Aol<Pattern>, scope: &Scope) -> Out<Scalar> {
        let checker = self.comp.units[scope.unit].checker;
        let t = checker.literal_pattern_ty(p).ok_or("a literal pattern the checker did not type")?;
        let TypeNode::Con(name) = checker.types().node(t) else {
            return Err(format!("a literal pattern of type `{}`", checker.show(t)));
        };
        match name.as_str() {
            "@Nat" => Ok(Scalar::Nat),
            "@Int" => Ok(Scalar::Int),
            n => super::MACHINE_TYPES
                .iter()
                .map(|(m, _)| *m)
                .find(|m| *m == n)
                .map(Scalar::Machine)
                .ok_or_else(|| format!("a literal pattern of type `{n}`")),
        }
    }

    fn literal(&self, p: Aol<Pattern>) -> Out<Lit> {
        match self.ast().pat(p) {
            Pattern::Int(n) => Ok(Lit::Int(*n)),
            Pattern::Real(x) => Ok(Lit::Real(*x)),
            Pattern::Str(s) => Ok(Lit::Str(*s)),
            _ => Err("a range bound that is not a literal".into()),
        }
    }

    /// The case tree of `rows` over the values `occs`, each a variable.
    fn case_tree(&mut self, mut occs: Vec<Raw>, mut rows: Vec<Row>, scope: &Scope, span: Span) -> Out<Raw> {
        loop {
            for row in rows.iter_mut() {
                for c in 0..row.pats.len() {
                    let Pat::Rest { .. } = &row.pats[c] else { continue };
                    let Pat::Rest { name, shape, inner } = std::mem::replace(&mut row.pats[c], Pat::Any(None)) else { unreachable!("a rest") };
                    let values = shape.fields.iter().map(|(l, _)| raw(RawKind::Field(Box::new(occs[c].clone()), l.as_str().into()), span)).collect();
                    let built = self.build_record(&shape, values, None, span)?;
                    row.binds.push((name, built));
                    row.pats[c] = *inner;
                }
                for (c, p) in row.pats.iter_mut().enumerate() {
                    if let Pat::Any(Some(x)) = p {
                        row.binds.push((*x, occs[c].clone()));
                        *p = Pat::Any(None);
                    }
                }
            }
            if let Some(c) = rows.iter().find_map(|r| r.pats.iter().position(|p| matches!(p, Pat::Record { .. }))) {
                self.expand_record(&mut occs, &mut rows, c, span)?;
                continue;
            }
            let tuple = rows.iter().find_map(|r| r.pats.iter().enumerate().find_map(|(c, p)| match p {
                Pat::Tuple(items) => Some((c, items.len())),
                _ => None,
            }));
            let Some((c, n)) = tuple else { break };
            let parts: Vec<Raw> =
                (0..n).map(|i| raw(RawKind::Fst(Box::new((0..i).fold(occs[c].clone(), |acc, _| raw(RawKind::Snd(Box::new(acc)), span)))), span)).collect();
            for row in rows.iter_mut() {
                let items = match std::mem::replace(&mut row.pats[c], Pat::Any(None)) {
                    Pat::Tuple(items) if items.len() == n => items,
                    Pat::Any(_) => vec![Pat::Any(None); n],
                    _ => return Err("a tuple pattern beside another of a different length".into()),
                };
                row.pats.splice(c..=c, items);
            }
            occs.splice(c..=c, parts);
        }
        self.strings_as_views(&mut rows, scope)?;
        let Some(first) = rows.first() else {
            return Err("a match whose cases the kernel cannot see are covered".into());
        };
        match first.pats.iter().position(|p| !matches!(p, Pat::Any(_))) {
            None => self.leaf(occs, rows, scope, span),
            Some(c) => match &first.pats[c] {
                Pat::Ctor { key, .. } => {
                    let key = *key;
                    self.split_constructors(occs, rows, c, key, scope, span)
                }
                Pat::Test(t) => {
                    let t = t.clone();
                    self.split_test(occs, rows, c, t, scope, span)
                }
                Pat::View { id, f, .. } => {
                    let (id, f) = (id.clone(), f.clone());
                    self.split_view(occs, rows, c, id, f, scope, span)
                }
                Pat::Any(_) | Pat::Tuple(_) | Pat::Record { .. } | Pat::Rest { .. } => unreachable!("taken apart above"),
            },
        }
    }

    /// The first row matches whatever is left: its body, behind its guard.
    fn leaf(&mut self, occs: Vec<Raw>, mut rows: Vec<Row>, scope: &Scope, span: Span) -> Out<Raw> {
        let row = rows.remove(0);
        let mut inner = scope.clone();
        let mut lets = Vec::new();
        for (x, value) in row.binds {
            match &value.kind {
                RawKind::Var(n, args) if args.is_empty() => inner.locals.push((x, n.clone())),
                _ => {
                    let k = inner.bind(x);
                    lets.push((k, value));
                }
            }
        }
        let wrap = |body: Raw| lets.iter().rev().fold(body, |b, (n, v)| raw(RawKind::Let(n.clone(), None, Box::new(v.clone()), Box::new(b)), span));
        let body = wrap(self.term(row.body, &inner)?);
        let Some(guard) = row.guard else { return Ok(body) };
        if inner.row.is_some() && self.effectful(guard, &inner) {
            return Err("a guard that performs effects".into());
        }
        let guard = wrap(self.expr(guard, &inner)?);
        let rest = self.case_tree(occs, rows, scope, span)?;
        Ok(raw(RawKind::If(Box::new(guard), Box::new(body), Box::new(rest)), span))
    }

    /// One kernel match on column `c`, which some row takes apart by a
    /// constructor of `key`.
    fn split_constructors(&mut self, occs: Vec<Raw>, rows: Vec<Row>, c: usize, key: Key, scope: &Scope, span: Span) -> Out<Raw> {
        let data = self.data.get(&key).ok_or_else(|| format!("`{}` is not a declared type", key.1))?;
        let (data_name, indexed, variants) = (data.name.clone(), data.indexed, data.variants.clone());
        let named: Vec<StrId> = rows
            .iter()
            .filter_map(|r| match &r.pats[c] {
                Pat::Ctor { tag, .. } => Some(*tag),
                _ => None,
            })
            .collect();
        if rows.iter().any(|r| matches!(&r.pats[c], Pat::Ctor { key: k, .. } if *k != key)) {
            return Err("a column matched by constructors of different types".into());
        }
        if rows.iter().any(|r| matches!(&r.pats[c], Pat::Test(_) | Pat::View { .. })) {
            return Err("a column matched by constructors and by literals or a sequence view".into());
        }
        let mut inner = scope.clone();
        inner.refined |= indexed;
        let mut arms = Vec::new();
        for (tag, ctx_count, payload) in variants.iter().filter(|(t, ..)| named.contains(t)) {
            let arity = ctx_count + payload.len();
            let names: Vec<Name> = (0..arity).map(|_| self.fresh()).collect();
            let mut sub_occs = occs.clone();
            sub_occs.splice(c..=c, names.iter().map(|n| var(n, span)));
            let sub_rows: Vec<Row> = rows
                .iter()
                .filter_map(|r| {
                    let fields = match &r.pats[c] {
                        Pat::Ctor { tag: t, fields, .. } if t == tag => fields.clone(),
                        Pat::Ctor { .. } => return None,
                        _ => vec![Pat::Any(None); arity],
                    };
                    let mut r = r.clone();
                    r.pats.splice(c..=c, fields);
                    Some(r)
                })
                .collect();
            let body = self.case_tree(sub_occs, sub_rows, &inner, span)?;
            let fields = names.into_iter().map(|n| (None, n)).collect();
            arms.push(RawArm { pattern: RawPattern::Ctor { data: Some(data_name.clone()), tag: tag.as_str().into(), fields }, body, span });
        }
        if arms.len() < variants.len() {
            let mut rest_occs = occs.clone();
            rest_occs.remove(c);
            let rest: Vec<Row> = rows
                .iter()
                .filter(|r| matches!(r.pats[c], Pat::Any(_)))
                .map(|r| {
                    let mut r = r.clone();
                    r.pats.remove(c);
                    r
                })
                .collect();
            let body = self.case_tree(rest_occs, rest, &inner, span)?;
            arms.push(RawArm { pattern: RawPattern::Any(None), body, span });
        }
        Ok(raw(RawKind::Match(Box::new(occs[c].clone()), arms), span))
    }

    /// `let v = f x`, `x` column `c`: a new column `v` for the rows that view
    /// `x` by `f`, which match anything at `x` from then on.
    #[allow(clippy::too_many_arguments)]
    fn split_view(&mut self, mut occs: Vec<Raw>, rows: Vec<Row>, c: usize, id: String, f: Raw, scope: &Scope, span: Span) -> Out<Raw> {
        let name = self.fresh();
        let viewed = super::app(f, occs[c].clone());
        occs.push(var(&name, span));
        let rows = rows
            .into_iter()
            .map(|mut r| {
                let inner = match &mut r.pats[c] {
                    Pat::View { id: i, inner, .. } if *i == id => {
                        let inner = std::mem::replace(&mut **inner, Pat::Any(None));
                        r.pats[c] = Pat::Any(None);
                        inner
                    }
                    _ => Pat::Any(None),
                };
                r.pats.push(inner);
                r
            })
            .collect();
        let tree = self.case_tree(occs, rows, scope, span)?;
        Ok(raw(RawKind::Let(name, None, Box::new(viewed), Box::new(tree)), span))
    }

    /// `if` the first row's test on column `c` holds, with the rows that may
    /// still match on each side.
    fn split_test(&mut self, occs: Vec<Raw>, rows: Vec<Row>, c: usize, test: Test, scope: &Scope, span: Span) -> Out<Raw> {
        if rows.iter().any(|r| matches!(r.pats[c], Pat::Ctor { .. } | Pat::View { .. })) {
            return Err("a column matched by literals and by constructors or a sequence view".into());
        }
        let cond = self.test_raw(&test, occs[c].clone(), span)?;
        // Two equality tests on different literals never both hold.
        let excludes = |other: &Test| matches!((&test.kind, &other.kind), (TestKind::Eq(a), TestKind::Eq(b)) if a != b);
        let mut yes = Vec::new();
        let mut no = Vec::new();
        for r in rows {
            match &r.pats[c] {
                Pat::Test(t) if *t == test => {
                    let mut r = r.clone();
                    r.pats[c] = Pat::Any(None);
                    yes.push(r);
                }
                Pat::Test(t) if excludes(t) => no.push(r),
                _ => {
                    yes.push(r.clone());
                    no.push(r);
                }
            }
        }
        let yes = self.case_tree(occs.clone(), yes, scope, span)?;
        let no = self.case_tree(occs, no, scope, span)?;
        Ok(raw(RawKind::If(Box::new(cond), Box::new(yes), Box::new(no)), span))
    }

    /// Whether `x` passes `test`, a `Bool`.
    fn test_raw(&mut self, test: &Test, x: Raw, span: Span) -> Out<Raw> {
        self.ensure_bool();
        let lit = |elab: &mut Self, l: &Lit| elab.literal_raw(test.scalar, l, span);
        let le = |elab: &mut Self, a: Raw, b: Raw| elab.compare(test.scalar, "<=", a, b, span);
        match &test.kind {
            TestKind::Eq(l) => {
                let l = lit(self, l)?;
                self.compare(test.scalar, "==", x, l, span)
            }
            TestKind::Range(lo, None) => {
                let lo = lit(self, lo)?;
                le(self, lo, x)
            }
            TestKind::Range(lo, Some(hi)) => {
                let (lo, hi) = (lit(self, lo)?, lit(self, hi)?);
                let above = le(self, lo, x.clone())?;
                let below = le(self, x, hi)?;
                Ok(super::app(super::app(var("&&", span), above), below))
            }
        }
    }

    /// `a op b` at `scalar`: the prelude's comparison on `@Nat` and `@Int`,
    /// a postulated one on another machine type.
    fn compare(&mut self, scalar: Scalar, op: &str, a: Raw, b: Raw, span: Span) -> Out<Raw> {
        match scalar {
            Scalar::Nat | Scalar::Int => Ok(raw(RawKind::Operator(op.into(), vec![a, b]), span)),
            Scalar::Machine(ty) => {
                let t = self.machine_type(ty, span)?;
                let arrow = |d: Raw, c: Raw| raw(RawKind::Pi("_".into(), Box::new(d), Box::new(c)), span);
                let sig = arrow(t.clone(), arrow(t, var("Bool", span)));
                let f = self.postulate(&format!("{ty}.{op}"), sig, span)?;
                Ok(super::app(super::app(f, a), b))
            }
        }
    }

    /// Literal `l` as a value of `scalar`, as an expression elaborates it.
    fn literal_raw(&mut self, scalar: Scalar, l: &Lit, span: Span) -> Out<Raw> {
        let nat = |n: i64| raw(RawKind::Nat(n.unsigned_abs()), span);
        match (scalar, l) {
            (Scalar::Nat, Lit::Int(n)) if *n >= 0 => Ok(nat(*n)),
            (Scalar::Int, Lit::Int(n)) if *n < 0 => Ok(raw(RawKind::Operator("neg".into(), vec![nat(*n)]), span)),
            (Scalar::Int, Lit::Int(n)) => Ok(raw(RawKind::Ann(Box::new(nat(*n)), Box::new(var("@Int", span))), span)),
            (Scalar::Machine(ty), lit) => {
                let t = self.machine_type(ty, span)?;
                let name = match lit {
                    Lit::Int(n) => format!("{ty} {n}"),
                    Lit::Real(x) => format!("{ty} {x:?}"),
                    Lit::Str(s) => format!("{ty} {:?}", s.as_str()),
                };
                self.postulate(&name, t, span)
            }
            _ => Err("a literal pattern of another type than its scrutinee".into()),
        }
    }
}

/// The bytes of string `s` as `@Int` literal tests, one per step of the
/// string's view.
fn byte_tests(s: StrId) -> Vec<Pat> {
    s.as_str().bytes().map(|b| Pat::Test(Test { scalar: Scalar::Int, kind: TestKind::Eq(Lit::Int(i64::from(b))) })).collect()
}

// Note [Matches on indices that are not variables]
//
// The kernel's match abstracts the matched value's indices in the motive,
// so each must be a variable.
// See Note [Matches lower to the recursor].
// The frontend also matches `v : Vec a (n + 1)`, where in the `Cons` arm the
// constructor's `k + 1` meets `n + 1` and unification solves `k := n`
// (Frontend-Index-Refinement). The elaboration states that step, as
// Data-Ford states a constructor's indices, by generalising the index with
// an equation, as Goguen, McBride and McKinna's specialisation does:
//
//     ((\i w => w |> \ | arms') : (i: @Nat) -> (w: Vec a i) -> i ~ n + 1 -> T) (n + 1) v (@refl (n + 1))
//
// so the kernel's match is on `w`, whose index is the variable `i`, and
// each arm takes the equation `e`, refined to `k + 1 ~ n + 1`. The prelude's
// equality on `@Nat` walks the successors on both sides, so `e` is a proof
// of `k ~ n` as it stands.
// See Note [Successor chains are walked, not recursed]. An arm then sees each field whose type mentions `k`
// at `n` instead, by a cast along that equation:
//
//     t' = @cast (Vec a k) (Vec a n) (@transp k (\m => Vec a k ~ Vec a m) (@refl (Vec a k)) n e) t
//
// with the field's type read off the constructor as the kernel has it.
// `D a ~ D a'` does not compute (Eq-Data-Stuck), so the proof transports
// the reflexive one into a proposition, which `@transp` allows. A `k` the
// arm binds is the solution `n` too, as the frontend sees it. An arm
// whose constructor's index can never meet the value's, `0` against
// `n + 1`, has an equation that is `@Bottom`, and its body is `@absurd` of
// it. A catch-all arm ignores the equation.
//
// Only one index that is a size is generalised, and only when each arm's
// constructor states it as a variable of its own plus a numeral no larger
// than the value's, or as a numeral: the cases where unification solves a
// constructor variable, which covers `tail` in INDEXED_FAMILIES. Any other
// match is left as it is, and the kernel names it.

impl Elab<'_, '_, '_> {
    /// The match of `scrut` by `arms` at `site`, the match as a function,
    /// when the matched value's type has a size index that is not a
    /// variable: the index generalised with an equation, and the arms
    /// casting along it. `None` when the match is not of that shape.
    /// See Note [Matches on indices that are not variables].
    pub(super) fn generalised(&mut self, site: Aol<Expr>, scrut: &Raw, arms: &[RawArm], scope: &Scope, span: Span) -> Out<Option<Raw>> {
        if scope.row.is_some() {
            return Ok(None);
        }
        let checker = self.comp.units[scope.unit].checker;
        let Some(t) = checker.expr_ty(site) else { return Ok(None) };
        let types = checker.types();
        let TypeNode::Arrow(dom, cod, _) = types.node(t) else { return Ok(None) };
        let mut head = dom;
        let mut args = Vec::new();
        while let TypeNode::App(f, a) = types.node(head) {
            args.push(a);
            head = f;
        }
        args.reverse();
        let TypeNode::Con(name) = types.node(head) else { return Ok(None) };
        let Some(key) = self.type_key(None, name, scope) else { return Ok(None) };
        let Some(data) = self.data.get(&key) else { return Ok(None) };
        if !data.indexed || data.params.len() != args.len() {
            return Ok(None);
        }
        let (params, ctors) = (data.params.clone(), data.ctors.clone());
        let uniform = ctors
            .iter()
            .map(|c| match &c.result {
                None => params.len(),
                Some(r) => raw_spine(r).iter().zip(&params).take_while(|(a, p)| p.as_str() != "_" && matches!(&a.kind, RawKind::Var(n, l) if l.is_empty() && **n == *p.as_str())).count(),
            })
            .min()
            .unwrap_or(params.len());
        let mut general = Vec::new();
        for (j, a) in args.iter().enumerate().skip(uniform) {
            match types.node(*a) {
                TypeNode::Var(_) => {}
                TypeNode::Nat(_) | TypeNode::NatAdd(..) => general.push(j),
                _ => return Ok(None),
            }
        }
        let [j] = general[..] else { return Ok(None) };
        let (rest, offset) = split_size(types, args[j]);
        let arg_raws = args.iter().map(|a| self.frontend_type(*a, scope)).collect::<Out<Vec<_>>>()?;
        let size = arg_raws[j].clone();
        let rest = rest.map(|r| self.frontend_type(r, scope)).transpose()?;
        let result = self.frontend_type(cod, scope)?;
        let former = self.reference(key, scope)?;
        let (index, w, e) = (self.fresh(), self.fresh(), self.fresh());
        let applied = arg_raws.iter().enumerate().fold(var(&former, span), |acc, (i, a)| app(acc, if i == j { var(&index, span) } else { a.clone() }));

        let mut out = Vec::new();
        for arm in arms {
            let (pattern, body) = match &arm.pattern {
                RawPattern::Any(Some(_)) => return Ok(None),
                RawPattern::Any(None) => (arm.pattern.clone(), arm.body.clone()),
                RawPattern::Ctor { data, tag, fields } => {
                    let Some(ctor) = ctors.iter().find(|c| c.name == *tag) else { return Ok(None) };
                    let Some(stated) = &ctor.result else { return Ok(None) };
                    let stated = raw_spine(stated);
                    let Some((own, own_offset)) = stated.get(j).and_then(|r| split_raw_size(r)) else { return Ok(None) };
                    let absurd = || raw(RawKind::Prim(Primitive::Absurd, vec![raw(RawKind::Hole, span), var(&e, span)]), span);
                    match own {
                        None if rest.is_none() && own_offset == offset => (arm.pattern.clone(), arm.body.clone()),
                        None if rest.is_none() || own_offset < offset => (arm.pattern.clone(), absurd()),
                        Some(x) if own_offset <= offset => {
                            let Some(p) = ctor.fields.iter().position(|(n, _)| *n == x) else { return Ok(None) };
                            let solution = match (&rest, offset - own_offset) {
                                (Some(r), 0) => r.clone(),
                                (Some(r), d) => raw(RawKind::Operator("+".into(), vec![r.clone(), raw(RawKind::Nat(d), span)]), span),
                                (None, d) => raw(RawKind::Nat(d), span),
                            };
                            let mut binders: Vec<(Option<Name>, Name)> = fields.clone();
                            let named = binders.get(p).is_some_and(|(_, b)| &**b != "_");
                            for b in binders.iter_mut().filter(|(_, b)| &**b == "_") {
                                b.1 = self.fresh();
                            }
                            let Some(body) = self.cast_fields(ctor, &params, uniform, &arg_raws, &binders, p, &solution, &e, named, arm.body.clone(), span) else {
                                return Ok(None);
                            };
                            (RawPattern::Ctor { data: data.clone(), tag: tag.clone(), fields: binders }, body)
                        }
                        _ => return Ok(None),
                    }
                }
            };
            out.push(RawArm { pattern, body: raw(RawKind::Lam(e.clone(), None, Box::new(body)), arm.span), span: arm.span });
        }
        let pi = |n: &Name, d: Raw, c: Raw| raw(RawKind::Pi(n.clone(), Box::new(d), Box::new(c)), span);
        let equation = raw(RawKind::Eq(Box::new(var(&index, span)), Box::new(size.clone())), span);
        let ty = pi(&index, var("@Nat", span), pi(&w, applied, pi(&e, equation, result)));
        let matched = raw(RawKind::Match(Box::new(var(&w, span)), out), span);
        let lams = raw(RawKind::Lam(index, None, Box::new(raw(RawKind::Lam(w, None, Box::new(matched)), span))), span);
        let refl = raw(RawKind::Prim(Primitive::Refl, vec![size.clone()]), span);
        let generalised = raw(RawKind::Ann(Box::new(lams), Box::new(ty)), span);
        Ok(Some(app(app(app(generalised, size), scrut.clone()), refl)))
    }

    /// `body`, in the arm of `ctor` whose field `p` the equation `e` solves
    /// as `solution`: each later field whose type mentions field `p` cast
    /// to its type at `solution`, and field `p` itself the solution when
    /// the arm `named` it. The fields are bound as `binders`; the
    /// constructor's types read its parameters as `args`. `None` when a
    /// field's type mentions an index parameter.
    #[allow(clippy::too_many_arguments)]
    fn cast_fields(&mut self, ctor: &RawConstructor, params: &[StrId], uniform: usize, args: &[Raw], binders: &[(Option<Name>, Name)], p: usize, solution: &Raw, e: &Name, named: bool, body: Raw, span: Span) -> Option<Raw> {
        let x = ctor.fields[p].0.clone();
        let own = var(&binders[p].1, span);
        let mut casts = Vec::new();
        for (q, (_, field_ty)) in ctor.fields.iter().enumerate().skip(p + 1) {
            if !self.raw_mentions(field_ty, &x) {
                continue;
            }
            if params[uniform..].iter().any(|i| i.as_str() != "_" && self.raw_mentions(field_ty, i.as_str())) {
                return None;
            }
            // The field's type with field `p` at `at`, the other names at
            // what the arm has for them, bound apart so none captures.
            let at = |elab: &mut Self, value: Raw| {
                let mut named: Vec<(Name, Raw)> = params[..uniform].iter().zip(args).filter(|(n, _)| n.as_str() != "_").map(|(n, a)| (Name::from(n.as_str()), a.clone())).collect();
                named.extend(ctor.fields[..q].iter().zip(binders).filter(|((n, _), _)| &**n != "_").map(|((n, _), (_, b))| (n.clone(), if *n == x { value.clone() } else { var(b, span) })));
                let fresh: Vec<Name> = named.iter().map(|_| elab.fresh()).collect();
                let inner = named.iter().zip(&fresh).rev().fold(field_ty.clone(), |acc, ((n, _), f)| raw(RawKind::Let(n.clone(), None, Box::new(var(f, span)), Box::new(acc)), span));
                named.into_iter().zip(&fresh).rev().fold(inner, |acc, ((_, v), f)| raw(RawKind::Let(f.clone(), None, Box::new(v), Box::new(acc)), span))
            };
            let m = self.fresh();
            let from = at(self, own.clone());
            let to = at(self, solution.clone());
            let motive = raw(RawKind::Lam(m.clone(), None, Box::new(raw(RawKind::Eq(Box::new(from.clone()), Box::new(at(self, var(&m, span)))), span))), span);
            let refl = raw(RawKind::Prim(Primitive::Refl, vec![from.clone()]), span);
            let proof = raw(RawKind::Prim(Primitive::Transp, vec![own.clone(), motive, refl, solution.clone(), var(e, span)]), span);
            let cast = raw(RawKind::Prim(Primitive::Cast, vec![from, to, proof, var(&binders[q].1, span)]), span);
            casts.push((self.fresh(), binders[q].1.clone(), cast));
        }
        let mut body = body;
        if named {
            body = raw(RawKind::Let(binders[p].1.clone(), None, Box::new(solution.clone()), Box::new(body)), span);
        }
        for (fresh, binder, _) in casts.iter().rev() {
            body = raw(RawKind::Let(binder.clone(), None, Box::new(var(fresh, span)), Box::new(body)), span);
        }
        for (fresh, _, cast) in casts.into_iter().rev() {
            body = raw(RawKind::Let(fresh, None, Box::new(cast), Box::new(body)), span);
        }
        Some(body)
    }
}

/// The arguments of `r` as an application spine.
fn raw_spine(r: &Raw) -> Vec<&Raw> {
    let mut args = Vec::new();
    let mut r = r;
    while let RawKind::App(f, a) = &r.kind {
        args.push(&**a);
        r = f;
    }
    args.reverse();
    args
}

/// A constructor's stated size index as a variable of its own plus a
/// numeral, or a numeral alone.
fn split_raw_size(r: &Raw) -> Option<(Option<Name>, u64)> {
    match &r.kind {
        RawKind::Var(x, l) if l.is_empty() => Some((Some(x.clone()), 0)),
        RawKind::Nat(c) => Some((None, *c)),
        RawKind::Operator(op, args) if &**op == "+" => match (args.first().map(|a| &a.kind), args.get(1).map(|b| &b.kind)) {
            (Some(RawKind::Var(x, l)), Some(RawKind::Nat(c))) | (Some(RawKind::Nat(c)), Some(RawKind::Var(x, l))) if l.is_empty() => Some((Some(x.clone()), *c)),
            (Some(RawKind::Nat(a)), Some(RawKind::Nat(b))) => Some((None, a + b)),
            _ => None,
        },
        _ => None,
    }
}

/// The checker's size `t` as the rest and a numeral added to it.
fn split_size(types: &frontend::typing::types::Types, t: Type) -> (Option<Type>, u64) {
    match types.node(t) {
        TypeNode::Nat(c) => (None, c),
        TypeNode::NatAdd(a, b) => match (types.node(a), types.node(b)) {
            (_, TypeNode::Nat(c)) => {
                let (r, d) = split_size(types, a);
                (r, c + d)
            }
            (TypeNode::Nat(c), _) => {
                let (r, d) = split_size(types, b);
                (r, c + d)
            }
            _ => (Some(t), 0),
        },
        _ => (Some(t), 0),
    }
}
