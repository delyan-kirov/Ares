//! Records as kernel terms: nested pairs over a row of named fields.
//! See Note [Records as nested pairs].
//!
//! Entry points: [`Elab::written_record`] and [`Elab::checker_record`] for
//! types, [`Elab::record_literal`], [`Elab::record_field`] and
//! [`Elab::promoted`] for values, [`Elab::adapt_use`] and
//! [`Elab::struct_as_record`] where the frontend relates a record to
//! another type.

use std::collections::HashMap;

use frontend::{Expr, FieldInit, RecField, Ty, Type, TypeNode};
use utilities::{Aol, Span, StrId};

use super::{app, level_above, raw, sort, var, Elab, Out, Scope, STRUCT_TAG};
use crate::syntax::{Item, ItemBody, LevelArg, Raw, RawArm, RawConstructor, RawKind, RawLevel, RawPattern};
use crate::term::Name;

// Note [Records as nested pairs]
//
// A record type is structural: `{x: A, y: B}` and `{y: B, x: A}` are one
// type, and `{x: A | r}` is any record with a field `x: A`, the rest of its
// fields the row `r`. The kernel has no records. A record row is data,
//
//     @Fields = Empty | Extend { l: @Field, t: @Type 1, r: @Fields }
//
// each field name a postulated `@Field`, and a record is the nested pairs
// its row computes to, by the recursor:
//
//     @Rec Empty              = @Unit
//     @Rec (Extend l t r)     = { @Slot l t, @Rec r }
//
// where `@Slot l t` holds a `t` under the name `l`, so records with the
// same types under different names are different types. A row stores
// types, so `@Fields` is in `@Type 2`, and a row variable `&{r: @Row}` used
// as a record's tail is an `@Fields`.
//
// The frontend's rows are unordered and the kernel's are ordered: a
// record's fields are sorted by name (fields of one name keep their order,
// the first the one a projection reads), its row variable last. A field is
// then a projection at its position, `(p.1.0).v` for the second; a literal
// the pairs in that order; an update or extension a record built from the
// old one's projections, ending in its tail `p.1.1`; and a record pattern a
// projection per field, `..rest` the record of the fields it leaves.
//
// Where the order does not survive, the elaboration converts:
//
// - Instantiating a row variable puts the fields it stands for after the
//   written ones: `{x: A | r}` at `r = {a: C}` is `{x, a}` in the kernel
//   and `{a, x}` sorted. A use of a definition that instantiates a record
//   row that way is eta-expanded with the permutation between the two
//   (`adapt_use`), at the arrows of its signature.
// - A struct passed where a record is expected (the frontend's bridge from
//   a struct to an open row) is the record of its projections.
// - A value the checker promoted to a record at an argument (`f {1, 2}` or
//   `f 1` for `f : {x y: @Int} -> ..`) is the record of its components, as
//   the desugarer builds it.
//
// The bridge also relates a struct to a record away from any argument, as
// when a lambda's parameter, read as a record, is given a struct through a
// type variable (`foldl step Split.{ .. }`). The kernel then sees two
// types; such a definition is named, not reported, until the checker
// records where it used the bridge.

/// Whether a type mismatch, by its message, sets a record against a type
/// that is a struct in its place: the frontend's bridge from a struct to a
/// record row met where the elaboration does not convert.
pub(super) fn bridged(msg: &str) -> bool {
    if msg.starts_with("field `") && (msg.contains("of a value of type `@Rec ") || msg.contains("of a value of type `{@Slot ")) {
        return true;
    }
    let Some(rest) = msg.strip_prefix("expected `") else { return false };
    let Some((expected, found)) = rest.split_once("`, found `") else { return false };
    // A record shows as its pairs, `{@Slot x A, ..}`, or as `@Rec r` alone.
    let records = |t: &str| t.matches("{@Slot ").count() + t.matches("@Rec ").count() - t.matches(", @Rec ").count();
    records(expected) != records(found)
}

pub(super) const FIELD: &str = "@Field";
pub(super) const FIELDS: &str = "@Fields";
const SLOT: &str = "@Slot";
const REC: &str = "@Rec";

/// A record type as the elaboration reads it: its fields sorted by name,
/// each with its type, and the row variable it ends in, if open.
#[derive(Clone, Debug, Default)]
pub(super) struct RecShape {
    pub fields: Vec<(StrId, Raw)>,
    pub tail: Option<Name>,
}

impl RecShape {
    fn new(mut fields: Vec<(StrId, Raw)>, tail: Option<Name>) -> Self {
        fields.sort_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
        RecShape { fields, tail }
    }

    fn labels(&self) -> Vec<StrId> {
        self.fields.iter().map(|(n, _)| *n).collect()
    }
}

/// Field labels sorted as a record type sorts them.
fn sorted(mut labels: Vec<StrId>) -> Vec<StrId> {
    labels.sort_by(|a, b| a.as_str().cmp(b.as_str()));
    labels
}

/// The position of the `k`-th field named `l` in `labels`.
fn occurrence(labels: &[StrId], l: StrId, k: usize) -> Option<usize> {
    labels.iter().enumerate().filter(|(_, n)| **n == l).nth(k).map(|(i, _)| i)
}

/// Each label of `labels` with how many fields of its name come before it.
fn numbered(labels: &[StrId]) -> Vec<(StrId, usize)> {
    labels.iter().enumerate().map(|(i, l)| (*l, labels[..i].iter().filter(|m| *m == l).count())).collect()
}

fn snds(v: Raw, n: usize, span: Span) -> Raw {
    (0..n).fold(v, |acc, _| raw(RawKind::Snd(Box::new(acc)), span))
}

/// The field at position `i` of record `v`.
pub(super) fn project(v: Raw, i: usize, span: Span) -> Raw {
    let slot = raw(RawKind::Fst(Box::new(snds(v, i, span))), span);
    raw(RawKind::Field(Box::new(slot), "v".into()), span)
}

/// The fields of a record row of the checker's, in its order, and its tail.
pub(super) fn row_entries(types: &frontend::Types, mut t: Type) -> (Vec<(StrId, Type)>, Option<Type>) {
    let mut out = Vec::new();
    loop {
        match types.node(t) {
            TypeNode::RowField(l, ty, rest) => {
                out.push((l, ty));
                t = rest;
            }
            TypeNode::RowEmpty => return (out, None),
            _ => return (out, Some(t)),
        }
    }
}

/// The record row variables of signature `sig`: the tails of its record
/// types.
pub(super) fn record_tails(ast: &frontend::Ast, sig: Aol<Ty>, out: &mut Vec<StrId>) {
    match ast.ty(sig) {
        Ty::Record { fields, tail } => {
            out.extend(*tail);
            for f in ast.slice(*fields).iter() {
                record_tails(ast, f.ty, out);
            }
        }
        Ty::App(a, b) | Ty::SizeAdd(a, b) | Ty::SizeMul(a, b) => {
            record_tails(ast, *a, out);
            record_tails(ast, *b, out);
        }
        Ty::Arrow { from, to, .. } => {
            record_tails(ast, *from, out);
            record_tails(ast, *to, out);
        }
        Ty::Tuple(items) => {
            for t in ast.slice(*items).iter() {
                record_tails(ast, *t, out);
            }
        }
        Ty::Sized { size, elem } => {
            record_tails(ast, *size, out);
            record_tails(ast, *elem, out);
        }
        Ty::Con { .. } | Ty::Var(_) | Ty::Nat(_) | Ty::Unit | Ty::Term(_) | Ty::MetaE(_) => {}
    }
}

impl<'a> Elab<'_, 'a, '_> {
    /// `@Field`, `@Fields`, `@Slot` and `@Rec`, defined the first time a
    /// record needs them. See Note [Records as nested pairs].
    pub(super) fn fields_type(&mut self, span: Span) -> Out<Raw> {
        if self.items.defines(REC) {
            return Ok(var(FIELDS, span));
        }
        let unit = self.unit_type(span)?;
        let emit = |elab: &mut Self, name: &str, ty: Raw, body: ItemBody| {
            let item = Item { name: name.into(), span, level_params: Vec::new(), ty, body };
            elab.emit(item).map_err(|d| format!("the kernel refuses `{name}`: {}", d.root().msg))
        };
        let v = |n: &str| var(n, span);
        let pi = |n: &str, dom: Raw, cod: Raw| raw(RawKind::Pi(n.into(), Box::new(dom), Box::new(cod)), span);
        let lam = |n: &str, body: Raw| raw(RawKind::Lam(n.into(), None, Box::new(body)), span);

        emit(self, FIELD, sort(1, span), ItemBody::Axiom)?;
        let ctors = vec![
            RawConstructor { name: "Empty".into(), span, fields: Vec::new(), result: None },
            RawConstructor {
                name: "Extend".into(),
                span,
                fields: vec![("l".into(), v(FIELD)), ("t".into(), sort(1, span)), ("r".into(), v(FIELDS))],
                result: None,
            },
        ];
        emit(self, FIELDS, sort(2, span), ItemBody::Data(ctors))?;

        // A slot holds a value of a type at any level.
        let leveled = |elab: &mut Self, name: &str, ty: Raw, body: ItemBody| {
            let item = Item { name: name.into(), span, level_params: vec![("u".into(), span)], ty, body };
            elab.emit(item).map_err(|d| format!("the kernel refuses `{name}`: {}", d.root().msg))
        };
        let any = || raw(RawKind::Sort(level_above("u", span)), span);
        let ctor = RawConstructor { name: "mk".into(), span, fields: vec![("v".into(), v("t"))], result: None };
        leveled(self, SLOT, pi("l", v(FIELD), pi("t", any(), any())), ItemBody::Data(vec![ctor]))?;
        let arm = RawArm { pattern: RawPattern::Ctor { data: Some(SLOT.into()), tag: "mk".into(), fields: vec![(None, "x".into())] }, body: v("x"), span };
        let body = lam("l", lam("t", lam("s", raw(RawKind::Match(Box::new(v("s")), vec![arm]), span))));
        let slot_lt = app(app(v(SLOT), v("l")), v("t"));
        leveled(self, "@Slot.v", pi("l", v(FIELD), pi("t", any(), pi("s", slot_lt.clone(), v("t")))), ItemBody::Definition(body))?;

        // `@Fields.elim &{.m = 2} (\_ => @Type 1) @Unit (\l t r ih => {@Slot l t, ih}) r`.
        let level = LevelArg { name: "m".into(), level: RawLevel::Num(2), span };
        let elim = raw(RawKind::Var("@Fields.elim".into(), vec![level]), span);
        let motive = lam("_", sort(1, span));
        let pair = raw(RawKind::Sigma("_".into(), Box::new(slot_lt), Box::new(v("ih"))), span);
        let step = lam("l", lam("t", lam("r", lam("ih", pair))));
        let body = lam("row", [motive, unit, step, v("row")].into_iter().fold(elim, app));
        emit(self, REC, pi("_", v(FIELDS), sort(1, span)), ItemBody::Definition(body))?;
        Ok(var(FIELDS, span))
    }

    /// Field name `l` as a term.
    fn field_name(&mut self, l: StrId, span: Span) -> Out<Raw> {
        self.fields_type(span)?;
        self.postulate(&format!("{FIELD}.{l}"), var(FIELD, span), span)
    }

    /// A record row as a term.
    fn fields_row(&mut self, shape: &RecShape, span: Span) -> Out<Raw> {
        self.fields_type(span)?;
        let mut acc = match &shape.tail {
            Some(t) => var(t, span),
            None => var("@Fields.Empty", span),
        };
        for (l, t) in shape.fields.iter().rev() {
            let name = self.field_name(*l, span)?;
            acc = [name, t.clone(), acc].into_iter().fold(var("@Fields.Extend", span), app);
        }
        Ok(acc)
    }

    /// The type of the records of `shape`.
    /// It is the pairs `@Rec` computes to, `{@Slot x A, {@Slot y B, @Rec r}}`,
    /// so its fields' types may be at any levels; only a row variable's are
    /// at level 1.
    pub(super) fn record_type(&mut self, shape: &RecShape, span: Span) -> Out<Raw> {
        self.fields_type(span)?;
        let mut acc = match &shape.tail {
            Some(t) => app(var(REC, span), var(t, span)),
            None => self.unit_type(span)?,
        };
        for (l, t) in shape.fields.iter().rev() {
            let name = self.field_name(*l, span)?;
            let slot = app(app(var(SLOT, span), name), t.clone());
            acc = raw(RawKind::Sigma("_".into(), Box::new(slot), Box::new(acc)), span);
        }
        Ok(acc)
    }

    /// A record type as written, `{x: A, y: B | r}`.
    pub(super) fn written_record(&mut self, fields: &[RecField], tail: Option<StrId>, scope: &Scope, span: Span) -> Out<Raw> {
        let mut entries = Vec::new();
        for f in fields {
            entries.push((f.name, self.ty(f.ty, scope)?));
        }
        let tail = match tail {
            Some(t) if scope.is_local(t) => Some(scope.local(t).expect("a local").clone()),
            Some(t) => return Err(format!("the row variable `{t}`, which nothing binds")),
            None => None,
        };
        self.record_type(&RecShape::new(entries, tail), span)
    }

    /// A record row of the checker's.
    pub(super) fn checker_record(&mut self, row: Type, scope: &Scope) -> Out<RecShape> {
        let (entries, tail) = row_entries(self.comp.units[scope.unit].checker.types(), row);
        let mut fields = Vec::new();
        for (l, t) in entries {
            fields.push((l, self.frontend_type(t, scope)?));
        }
        let tail = match tail {
            None => None,
            Some(t) => match self.comp.units[scope.unit].checker.types().node(t) {
                TypeNode::Var(id) => match scope.vars.get(&id) {
                    Some(name) if scope.is_local(StrId::intern(name)) => Some(scope.local(StrId::intern(name)).expect("a local").clone()),
                    _ => return Err("a record row the checker left open".into()),
                },
                _ => return Err("a record row of an unexpected shape".into()),
            },
        };
        Ok(RecShape::new(fields, tail))
    }

    /// The checker's record row `row` without one field of each name in
    /// `drop`, the fields a written record names ahead of its row variable:
    /// what the variable stands for, as a term, and its fields' names.
    pub(super) fn record_row_without(&mut self, row: Type, drop: &[StrId], scope: &Scope) -> Out<(Raw, Vec<StrId>)> {
        let mut shape = self.checker_record(row, scope)?;
        for d in drop {
            let i = shape.fields.iter().position(|(n, _)| n == d).ok_or("a record row without a field its signature names")?;
            shape.fields.remove(i);
        }
        let labels = shape.labels();
        Ok((self.fields_row(&shape, Span::at(0))?, labels))
    }

    /// The record type the checker's `t` is, if it is one.
    pub(super) fn record_of(&mut self, t: Type, scope: &Scope) -> Option<Out<RecShape>> {
        match self.comp.units[scope.unit].checker.types().node(t) {
            TypeNode::Record(row) => Some(self.checker_record(row, scope)),
            _ => None,
        }
    }

    /// The field labels of the checker's record type `t`, sorted, and
    /// whether it is open; `None` when `t` is not a record.
    fn record_labels(&self, t: Type, scope: &Scope) -> Option<(Vec<StrId>, bool)> {
        let types = self.comp.units[scope.unit].checker.types();
        let TypeNode::Record(row) = types.node(t) else { return None };
        let (entries, tail) = row_entries(types, row);
        Some((sorted(entries.into_iter().map(|(l, _)| l).collect()), tail.is_some()))
    }

    /// A record of `shape` from a value per field, in its order, and the
    /// record its row variable stands for.
    pub(super) fn build_record(&mut self, shape: &RecShape, values: Vec<Raw>, tail: Option<Raw>, span: Span) -> Out<Raw> {
        let end = match (tail, &shape.tail) {
            (Some(t), Some(_)) => t,
            (None, None) => self.unit_value(span)?,
            _ => return Err("a record whose rest does not match its type".into()),
        };
        let pairs = values.into_iter().rev().fold(end, |acc, v| {
            let slot = raw(RawKind::Ctor { data: Some(SLOT.into()), tag: "mk".into(), fields: vec![(None, v)] }, span);
            raw(RawKind::Tuple(Box::new(slot), Box::new(acc)), span)
        });
        let ty = self.record_type(shape, span)?;
        Ok(raw(RawKind::Ann(Box::new(pairs), Box::new(ty)), span))
    }

    /// `v`, bound to a variable unless it is one, for `body` to use more
    /// than once.
    fn shared(&mut self, v: Raw, ty: Option<Raw>, body: impl FnOnce(&mut Self, Raw) -> Out<Raw>, span: Span) -> Out<Raw> {
        if matches!(&v.kind, RawKind::Var(_, args) if args.is_empty()) {
            return body(self, v);
        }
        let name = self.fresh();
        let inner = body(self, var(&name, span))?;
        Ok(raw(RawKind::Let(name, ty.map(Box::new), Box::new(v), Box::new(inner)), span))
    }

    // ## Values

    /// Field `name` of `r`, which elaborates `record`: a projection when
    /// the checker typed `record` a record, else `None`.
    pub(super) fn record_field(&mut self, record: Aol<Expr>, r: &Raw, name: StrId, scope: &Scope, span: Span) -> Option<Out<Raw>> {
        let t = self.comp.units[scope.unit].checker.expr_ty(record)?;
        let (labels, _) = self.record_labels(t, scope)?;
        Some(match labels.iter().position(|l| *l == name) {
            Some(i) => Ok(project(r.clone(), i, span)),
            None => Err(format!("the field `{name}`, which the record's type lacks")),
        })
    }

    /// Record literal `e`, `{ .x = a, .y = b }`, `{ .x = a | base }` or
    /// `{ .x = a, ..base }`, of the checker's record type: its fields' values
    /// already elaborated, by name, and `base`'s.
    pub(super) fn record_literal(&mut self, e: Aol<Expr>, values: Vec<(StrId, Raw)>, base: Option<(Aol<Expr>, Raw, bool)>, scope: &Scope, span: Span) -> Out<Raw> {
        let t = self.comp.units[scope.unit].checker.expr_ty(e).ok_or("a record whose type the checker did not record")?;
        let shape = self.record_of(t, scope).ok_or("a record literal the checker did not type a record")??;
        let Some((base_e, base_v, update)) = base else {
            let mut slots = Vec::new();
            for (l, _) in &shape.fields {
                let i = values.iter().position(|(n, _)| n == l).ok_or_else(|| format!("the field `{l}`, which the literal lacks"))?;
                slots.push(values[i].1.clone());
            }
            return self.build_record(&shape, slots, None, span);
        };
        let base_t = self.comp.units[scope.unit].checker.expr_ty(base_e).ok_or("a record whose base's type the checker did not record")?;
        let (base_labels, open) = self.record_labels(base_t, scope).ok_or("a record built from a value that is not a record")?;
        let base_ty = self.frontend_type(base_t, scope).ok();
        let new: Vec<StrId> = values.iter().map(|(n, _)| *n).collect();
        self.shared(
            base_v,
            base_ty,
            |elab, b| {
                let mut slots = Vec::new();
                for (l, k) in numbered(&shape.labels()) {
                    let given = new.contains(&l) && k == 0;
                    let slot = match given {
                        true => values.iter().find(|(n, _)| *n == l).expect("a given field").1.clone(),
                        // An extension stacks its fields on the base's, so
                        // the base's first `l` is the second of the result.
                        false => {
                            let k = if !update && new.contains(&l) { k - 1 } else { k };
                            let i = occurrence(&base_labels, l, k).ok_or_else(|| format!("the field `{l}`, which the base lacks"))?;
                            project(b.clone(), i, span)
                        }
                    };
                    slots.push(slot);
                }
                let tail = open.then(|| snds(b.clone(), base_labels.len(), span));
                elab.build_record(&shape, slots, tail, span)
            },
            span,
        )
    }

    /// Argument `e`, which the checker promoted to a record of the fields
    /// `names` (in that order), as that record: the components of a tuple
    /// literal, else of the value, one name for the value itself. `parts`
    /// elaborates a component.
    pub(super) fn promoted(&mut self, e: Aol<Expr>, names: &[StrId], scope: &Scope, span: Span, parts: &mut dyn FnMut(&mut Self, Aol<Expr>) -> Out<Raw>) -> Out<Raw> {
        let checker = self.comp.units[scope.unit].checker;
        let ty_of = |elab: &mut Self, x: Aol<Expr>| -> Out<Raw> {
            let t = checker.expr_ty(x).ok_or("a promoted argument whose type the checker did not record")?;
            elab.frontend_type(t, scope)
        };
        let (values, types): (Vec<Raw>, Vec<Raw>) = match self.ast().expr(e) {
            Expr::Tuple(items) if names.len() > 1 => {
                let items = self.ast().slice(*items).to_vec();
                let mut values = Vec::new();
                let mut types = Vec::new();
                for x in items {
                    types.push(ty_of(self, x)?);
                    values.push(parts(self, x)?);
                }
                (values, types)
            }
            _ if names.len() == 1 => {
                let ty = ty_of(self, e)?;
                (vec![parts(self, e)?], vec![ty])
            }
            _ => {
                let t = checker.expr_ty(e).ok_or("a promoted argument whose type the checker did not record")?;
                let TypeNode::Tuple(items) = checker.types().node(t) else { return Err("a promoted value that is not a tuple".into()) };
                let types = checker.types().items(items).into_iter().map(|t| self.frontend_type(t, scope)).collect::<Out<Vec<_>>>()?;
                let whole = parts(self, e)?;
                let ty = self.frontend_type(t, scope)?;
                let name = self.fresh();
                let values = (0..names.len()).map(|i| raw(RawKind::Fst(Box::new(snds(var(&name, span), i, span))), span)).collect();
                let names_types: Vec<(StrId, Raw)> = names.iter().copied().zip(types).collect();
                let built = self.named_record(names_types, values, span)?;
                return Ok(raw(RawKind::Let(name, Some(Box::new(ty)), Box::new(whole), Box::new(built)), span));
            }
        };
        if values.len() != names.len() {
            return Err("a promoted argument with another number of values than fields".into());
        }
        self.named_record(names.iter().copied().zip(types).collect(), values, span)
    }

    /// The closed record of fields `fields` (name and type), each with its
    /// value, in the order given.
    fn named_record(&mut self, fields: Vec<(StrId, Raw)>, values: Vec<Raw>, span: Span) -> Out<Raw> {
        let mut order: Vec<usize> = (0..fields.len()).collect();
        order.sort_by(|a, b| fields[*a].0.as_str().cmp(fields[*b].0.as_str()));
        let values = order.iter().map(|i| values[*i].clone()).collect();
        self.build_record(&RecShape::new(fields, None), values, None, span)
    }

    /// Value `v`, of the checker's type `found`, where the record type
    /// `expected` is: a struct is the record of its projections. `None`
    /// when there is nothing to convert.
    pub(super) fn struct_as_record(&mut self, v: &Raw, found: Type, expected: Type, scope: &Scope, span: Span) -> Option<Out<Raw>> {
        let types = self.comp.units[scope.unit].checker.types();
        let TypeNode::Record(_) = types.node(expected) else { return None };
        let mut head = found;
        while let TypeNode::App(f, _) = types.node(head) {
            head = f;
        }
        let TypeNode::Con(_) = types.node(head) else { return None };
        Some(self.record_of(expected, scope).expect("a record").and_then(|shape| {
            if shape.tail.is_some() {
                return Err("a struct passed where an open record is expected".into());
            }
            let fty = self.frontend_type(found, scope).ok();
            self.shared(
                v.clone(),
                fty,
                |elab, s| {
                    let values = shape.fields.iter().map(|(l, _)| raw(RawKind::Field(Box::new(s.clone()), l.as_str().into()), span)).collect();
                    elab.build_record(&shape, values, None, span)
                },
                span,
            )
        }))
    }

    // ## Row variables instantiated

    /// Use `applied` of the definition with signature `sig`, whose record
    /// row fields the use instantiates as `rows`: at the checker's type `t`
    /// for the use, the fields of each instantiated row moved into sorted
    /// order. See Note [Records as nested pairs].
    pub(super) fn adapt_use(&mut self, sig: Aol<Ty>, t: Type, rows: &HashMap<StrId, Vec<StrId>>, applied: Raw, scope: &Scope, span: Span) -> Out<Raw> {
        if !self.reorders(sig, rows) {
            return Ok(applied);
        }
        self.adapt(sig, t, rows, applied, true, scope, span)
    }

    /// Whether some record of written type `ty` has its fields out of
    /// order once its row variable is instantiated with the labels `rows`
    /// gives it.
    fn reorders(&self, ty: Aol<Ty>, rows: &HashMap<StrId, Vec<StrId>>) -> bool {
        let ast = self.ast();
        match ast.ty(ty) {
            Ty::Record { fields, tail } => {
                let written: Vec<StrId> = ast.slice(*fields).iter().map(|f| f.name).collect();
                let added = tail.and_then(|t| rows.get(&t)).cloned().unwrap_or_default();
                let mut kernel = sorted(written);
                kernel.extend(sorted(added));
                kernel != sorted(kernel.clone()) || ast.slice(*fields).iter().any(|f| self.reorders(f.ty, rows))
            }
            Ty::App(a, b) => self.reorders(*a, rows) || self.reorders(*b, rows),
            Ty::Arrow { from, to, .. } => self.reorders(*from, rows) || self.reorders(*to, rows),
            Ty::Tuple(items) => ast.slice(*items).iter().any(|t| self.reorders(*t, rows)),
            _ => false,
        }
    }

    /// `v`, of written type `ty` instantiated by `rows`, as a value of the
    /// checker's `t` when `forward`, else the other way round.
    #[allow(clippy::too_many_arguments)]
    fn adapt(&mut self, ty: Aol<Ty>, t: Type, rows: &HashMap<StrId, Vec<StrId>>, v: Raw, forward: bool, scope: &Scope, span: Span) -> Out<Raw> {
        if !self.reorders(ty, rows) {
            return Ok(v);
        }
        let types = self.comp.units[scope.unit].checker.types();
        match (self.ast().ty(ty), types.node(t)) {
            (Ty::Arrow { from, to, effect, .. }, TypeNode::Arrow(dom, cod, eff)) => {
                let pure = effect.as_ref().is_none_or(|r| self.ast().slice(r.entries).is_empty() && r.tail.is_none());
                if !pure || !matches!(types.node(eff), TypeNode::RowEmpty) {
                    return Err("a row-polymorphic record in an effectful function's type".into());
                }
                let (from, to) = (*from, *to);
                let x = self.fresh();
                let arg = self.adapt(from, dom, rows, var(&x, span), !forward, scope, span)?;
                let body = self.adapt(to, cod, rows, app(v, arg), forward, scope, span)?;
                Ok(raw(RawKind::Lam(x, None, Box::new(body)), span))
            }
            (Ty::Record { fields, tail }, TypeNode::Record(row)) => {
                if self.ast().slice(*fields).iter().any(|f| self.reorders(f.ty, rows)) {
                    return Err("a row-polymorphic record inside a record".into());
                }
                let written: Vec<StrId> = self.ast().slice(*fields).iter().map(|f| f.name).collect();
                let added = tail.and_then(|t| rows.get(&t)).cloned().unwrap_or_default();
                let mut kernel = sorted(written);
                kernel.extend(sorted(added));
                let checker = self.checker_record(row, scope)?;
                let sorted_labels = checker.labels();
                if sorted(kernel.clone()) != sorted_labels {
                    return Err("a record whose instantiated fields the checker's type does not list".into());
                }
                // Each field of the kernel's order, with its type, from the
                // checker's sorted one.
                let kernel_shape = RecShape {
                    fields: numbered(&kernel)
                        .into_iter()
                        .map(|(l, k)| checker.fields[occurrence(&sorted_labels, l, k).expect("the same labels")].clone())
                        .collect(),
                    tail: checker.tail.clone(),
                };
                let (from, to) = if forward { (kernel_shape, checker) } else { (checker, kernel_shape) };
                let from_labels = from.labels();
                let n = from_labels.len();
                self.shared(
                    v,
                    None,
                    |elab, r| {
                        let values = numbered(&to.labels())
                            .into_iter()
                            .map(|(l, k)| project(r.clone(), occurrence(&from_labels, l, k).expect("the same labels"), span))
                            .collect();
                        let tail = to.tail.is_some().then(|| snds(r.clone(), n, span));
                        elab.build_record(&to, values, tail, span)
                    },
                    span,
                )
            }
            _ => Err("a row-polymorphic record inside another type".into()),
        }
    }

    /// The record row variables `sig` declares among its `&` fields.
    pub(super) fn record_rows_of(&self, sig: Aol<Ty>) -> Vec<StrId> {
        let mut tails = Vec::new();
        record_tails(self.ast(), sig, &mut tails);
        tails
    }

    /// The struct a pattern of the checker's type `t` takes apart, if `t` is
    /// a declared struct.
    pub(super) fn struct_key_of(&self, t: Type, scope: &Scope) -> Option<super::Key> {
        let types = self.comp.units[scope.unit].checker.types();
        let mut head = t;
        while let TypeNode::App(f, _) = types.node(head) {
            head = f;
        }
        let TypeNode::Con(name) = types.node(head) else { return None };
        let key = self.type_key(None, name, scope)?;
        matches!(self.index.get(&key), Some((_, frontend::Item::Struct { .. }, _))).then_some(key)
    }

    /// The struct `key` updated: the fields given in `fields`, the rest
    /// projected from `base`.
    pub(super) fn struct_update(&mut self, site: Aol<Expr>, key: super::Key, fields: &[FieldInit], base_e: Aol<Expr>, scope: &Scope, span: Span) -> Out<Raw> {
        let base = self.expr(base_e, scope)?;
        // A base the checker read as a record, through the bridge, is
        // projected as one.
        let base_labels = self.comp.units[scope.unit].checker.expr_ty(base_e).and_then(|t| self.record_labels(t, scope)).map(|(l, _)| l);
        let data = self.data.get(&key).ok_or_else(|| format!("`{}` is not a declared type", key.1))?;
        let (_, ctx_count, payload) = data.variants.first().cloned().ok_or("a struct with no constructor")?;
        let data_name = data.name.clone();
        let base_ty = self.type_of(site, scope);
        let mut given: Vec<Option<Raw>> = vec![None; payload.len()];
        for f in fields {
            let FieldInit::Named { name, value } = f else { return Err("an update with a positional field".into()) };
            let i = payload.iter().position(|n| *n == Some(*name)).ok_or("a field the struct lacks")?;
            given[i] = Some(self.expr(*value, scope)?);
        }
        self.shared(
            base,
            base_ty,
            |elab, b| {
                let mut out: Vec<(Option<Name>, Raw)> = (0..ctx_count).map(|_| (None, super::hole(span))).collect();
                for (slot, name) in given.into_iter().zip(&payload) {
                    let value = match (slot, name) {
                        (Some(v), _) => v,
                        (None, Some(n)) => match &base_labels {
                            Some(labels) => project(b.clone(), labels.iter().position(|l| l == n).ok_or("a field the base lacks")?, span),
                            None => raw(RawKind::Field(Box::new(b.clone()), n.as_str().into()), span),
                        },
                        (None, None) => return Err("a struct field with no name".into()),
                    };
                    out.push((None, value));
                }
                let built = raw(RawKind::Ctor { data: Some(data_name), tag: STRUCT_TAG.into(), fields: out }, span);
                Ok(elab.annotate(site, built, scope))
            },
            span,
        )
    }
}
