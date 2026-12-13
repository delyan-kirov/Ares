//! Matches, lowered to the recursor. See Note [Matches lower to the recursor].
//!
//! Entry point: `Checker::check_match`.

use std::rc::Rc;

use utilities::{Code, Result, Span};

use super::{Checker, Context};
use crate::nbe::{quote, Lvl, Neutral, Val};
use crate::syntax::{Raw, RawArm, RawKind, RawPattern};
use crate::term::{rename, Name, Term};

// Note [Matches lower to the recursor]
//
// A match `s |> \ | D.Tag.{ x, y } => e | ...` is not a primitive of the
// kernel: it is elaborated to an application of `D.elim`, the way Lean
// compiles `match` to its recursors and Agda's case trees are justified by
// eliminators (Goguen, McBride and McKinna, "Eliminating dependent pattern
// matching", 2006). The term that comes out is an ordinary application, so
// the re-checker checks it by the recursor's rules alone; nothing here is
// trusted.
//
// The motive is the type expected of the match with the matched value
// abstracted: when `s` is a variable, `\is x => T` with `x` for `s` in `T`,
// and with `is` for the indices of `s`'s type, which must be distinct
// variables then. Each arm is the method of its constructor, which the
// recursor checks against the motive at that constructor's own indices:
// that is the frontend's index refinement, here justified by the
// recursor's own typing rule. A matched
// value whose indices are not variables, `v : Vec a (n + 1)`, would need
// the equations between them abstracted too, and is refused.
//
// A definition may call itself only structurally, on a recursive field of
// the constructor an arm matched: a call `f p1 .. t .. pk` of the global
// being defined, at the parameters in scope where the match is (or `_`),
// with the field `t` where the matched value stood and anything at its
// indices, is that field's induction hypothesis. Any other mention of the
// global is an error: the kernel has no general recursion. The parameters
// are the variables bound without a value: a `let` in scope is not one.

/// What makes a call of the global being defined an induction hypothesis
/// in one arm. See Note [Matches lower to the recursor].
struct Recursion<'a> {
    global: &'a Name,
    /// The variables in scope at the match, outermost first: a recursive
    /// call passes them on, but for the matched value and its indices.
    params: &'a [Name],
    scrut: Option<usize>,
    indices: &'a [usize],
    /// Each recursive field's binder, with its hypothesis's.
    fields: Vec<(Name, Name)>,
}

impl Checker<'_> {
    pub(super) fn check_match(&self, ctx: &mut Context, span: Span, scrut: &Raw, arms: &[RawArm], expected: &Val) -> Result<Term> {
        let (s, s_ty) = self.infer(ctx, scrut)?;
        let Val::Data(data) = s_ty.force(&self.sig).clone() else {
            return Err(self.error(
                Code::TypeMismatch,
                scrut.span,
                format!("a match takes apart a value of an inductive type, not `{}`", self.show(ctx, &s_ty)),
            ));
        };
        let decl = self.sig.data(data.data).clone();
        let name = self.sig.global(decl.global).name.clone();
        let depth = ctx.depth();
        let u = decl.uniform;
        let scrut_level = match s {
            Term::Var(ix) => Some(depth - 1 - ix),
            _ => None,
        };
        // Rule [Data-Elim]
        let mut indices: Vec<Lvl> = Vec::new();
        for v in &data.params[u..] {
            let level = match v.force(&self.sig) {
                Val::Neutral(n) => match **n {
                    Neutral::Var(l) => Some(l),
                    _ => None,
                },
                _ => None,
            };
            match level {
                Some(l) if !indices.contains(&l) && Some(l) != scrut_level => indices.push(l),
                _ => {
                    return Err(self
                        .error(
                            Code::Unsupported,
                            scrut.span,
                            format!("the kernel matches a `{name}` only when its indices are distinct variables, not `{}`", self.show(ctx, &s_ty)),
                        )
                        .with_note("the motive abstracts the indices; equations between them are not abstracted yet")
                        .with_help(format!("eliminate with `{name}.elim` and a motive of your own")));
                }
            }
        }
        let m = self.sort_of(ctx, expected, span)?;
        let motive = self.motive(ctx, expected, &decl.params[u..].iter().map(|p| p.name.clone()).collect::<Vec<_>>(), &indices, scrut_level);

        // See Note [Mutual inductive types]: the other members of the block
        // get the motive `\is x => @Top` and methods that return `@tt`.
        let layout = self.sig.layout(data.data);
        let block = decl.block.clone();
        let motives = (0..layout.members).map(|j| if j == layout.position { m.clone() } else { crate::level::Level::Zero });
        let levels: Rc<[crate::level::Level]> = data.levels.iter().cloned().chain(motives).collect();
        let mut ty = crate::nbe::global_type(&self.sig, decl.recursor, levels.clone());
        let mut term = Term::Global(decl.recursor, levels);
        let push = |ty: &mut Val, term: &mut Term, arg: Term, val: Val| {
            let Val::Pi(pi) = ty.force(&self.sig).clone() else { unreachable!("a recursor's type is a function type up to its major premise") };
            *ty = pi.cod.apply(&self.sig, val);
            *term = Term::app(term.clone(), arg);
        };
        for p in &data.params[..u] {
            push(&mut ty, &mut term, quote(&self.sig, depth, p), p.clone());
        }
        // A nested occurrence has no indices. See Note [Nested occurrences].
        let nested = decl.nested.clone();
        for j in 0..layout.members {
            let motive = if j == layout.position {
                motive.clone()
            } else {
                let indices = block.get(j).map_or(0, |member| self.sig.data(*member).params.len() - u);
                (0..=indices).fold(Term::Top, |body, _| Term::Lam("_".into(), None, Rc::new(body)))
            };
            let motive_val = self.eval(ctx, &motive);
            push(&mut ty, &mut term, motive, motive_val);
        }

        // A `let` before the match is not a parameter a recursive call
        // passes on. See Note [Matches lower to the recursor].
        let depth_now = ctx.depth();
        let kept: Vec<Lvl> = (0..depth_now).filter(|&l| ctx.env.is_bound(depth_now - 1 - l)).collect();
        let params: Vec<Name> = kept.iter().map(|&l| ctx.names[l as usize].clone()).collect();
        let at = |l: Lvl| kept.iter().position(|&k| k == l);
        let used = self.arms_by_constructor(&name, &decl, arms)?;
        for (j, &member) in block.iter().enumerate() {
            let other = self.sig.data(member).clone();
            for (index, ctor) in other.constructors.iter().enumerate() {
                let Val::Pi(pi) = ty.force(&self.sig).clone() else { unreachable!("a recursor takes a method per constructor") };
                let method = if j == layout.position {
                    self.method(ctx, &name, ctor, &used[index], arms, span, scrut, scrut_level.and_then(at), &indices.iter().filter_map(|&l| at(l)).collect::<Vec<_>>(), &params, layout.position)?
                } else {
                    let binders = ctor.surface.len() + ctor.recursive.iter().filter(|r| r.is_some()).count();
                    let tt = Raw { kind: RawKind::Prim(crate::syntax::Primitive::Tt, Vec::new()), span };
                    (0..binders).fold(tt, |b, _| Raw { kind: RawKind::Lam("_".into(), None, Box::new(b)), span })
                };
                let method = self.check(ctx, &method, &pi.dom)?;
                let val = self.eval(ctx, &method);
                push(&mut ty, &mut term, method, val);
            }
        }
        for n in nested.iter() {
            for (surface, recursive) in &n.constructors {
                let Val::Pi(pi) = ty.force(&self.sig).clone() else { unreachable!("a recursor takes a method per constructor") };
                let binders = surface.len() + recursive.iter().filter(|r| r.is_some()).count();
                let tt = Raw { kind: RawKind::Prim(crate::syntax::Primitive::Tt, Vec::new()), span };
                let method = (0..binders).fold(tt, |b, _| Raw { kind: RawKind::Lam("_".into(), None, Box::new(b)), span });
                let method = self.check(ctx, &method, &pi.dom)?;
                let val = self.eval(ctx, &method);
                push(&mut ty, &mut term, method, val);
            }
        }
        for v in &data.params[u..] {
            push(&mut ty, &mut term, quote(&self.sig, depth, v), v.clone());
        }
        let s_val = self.eval(ctx, &s);
        push(&mut ty, &mut term, s, s_val);
        if !self.conversion(ctx).conv_type(&ty, expected) {
            return Err(self.mismatch(ctx, span, expected, &ty));
        }
        Ok(term)
    }

    /// `\is x => T`: the type expected of the match, `expected`, with the
    /// matched variable and the variables of its indices abstracted.
    fn motive(&self, ctx: &Context, expected: &Val, index_names: &[Name], indices: &[Lvl], scrut: Option<Lvl>) -> Term {
        let depth = ctx.depth();
        let t = quote(&self.sig, depth, expected);
        let ni = indices.len() as Lvl;
        let inner = depth + ni + 1;
        let body = rename(&t, 0, &|ix| {
            let level = depth - 1 - ix;
            let moved = match indices.iter().position(|&l| l == level) {
                Some(j) => depth + j as Lvl,
                None if Some(level) == scrut => depth + ni,
                None => level,
            };
            inner - 1 - moved
        });
        let lam = Term::Lam("x".into(), None, Rc::new(body));
        index_names.iter().rev().fold(lam, |body, n| Term::Lam(n.clone(), None, Rc::new(body)))
    }

    /// For each constructor, the arm that handles it: its own, or the first
    /// catch-all. Every arm must name a constructor of `name` or be a
    /// catch-all, and every constructor must be handled.
    fn arms_by_constructor(&self, name: &Name, decl: &crate::signature::DataDecl, arms: &[RawArm]) -> Result<Vec<usize>> {
        let mut own: Vec<Option<usize>> = vec![None; decl.constructors.len()];
        let mut any = None;
        for (i, arm) in arms.iter().enumerate() {
            match &arm.pattern {
                RawPattern::Any(_) => {
                    any.get_or_insert(i);
                }
                RawPattern::Ctor { data, tag, .. } => {
                    if let Some(d) = data.as_ref().filter(|d| *d != name) {
                        return Err(self.error(Code::TypeMismatch, arm.span, format!("this match takes apart a `{name}`, not a `{d}`")));
                    }
                    let Some(c) = decl.constructors.iter().position(|c| c.name == *tag) else {
                        return Err(self.error(Code::UnknownSymbol, arm.span, format!("`{name}` has no constructor `{tag}`")));
                    };
                    if own[c].is_some() || any.is_some() {
                        return Err(self.error(Code::UnreachableArm, arm.span, format!("an earlier arm already matches `{name}.{tag}`")));
                    }
                    own[c] = Some(i);
                }
            }
        }
        own.iter()
            .zip(&decl.constructors)
            .map(|(arm, c)| {
                arm.or(any).ok_or_else(|| {
                    self.error(Code::NonExhaustiveMatch, arms[0].span, format!("this match does not cover `{name}.{}`", c.name))
                })
            })
            .collect()
    }

    /// The method for `ctor` that arm `arm` gives: `\fields ihs => body`, its
    /// recursive calls read as the hypotheses.
    #[allow(clippy::too_many_arguments)]
    fn method(
        &self,
        ctx: &Context,
        name: &Name,
        ctor: &crate::signature::ConstructorDecl,
        &arm: &usize,
        arms: &[RawArm],
        span: Span,
        scrut: &Raw,
        scrut_level: Option<usize>,
        indices: &[usize],
        params: &[Name],
        position: usize,
    ) -> Result<Raw> {
        let arm = &arms[arm];
        let n = ctor.surface.len();
        let mut binders: Vec<Name> = vec!["_".into(); n];
        let mut body = arm.body.clone();
        match &arm.pattern {
            RawPattern::Any(None) => {}
            // A catch-all that names the value matched binds it to the value.
            RawPattern::Any(Some(x)) => {
                body = Raw { kind: RawKind::Let(x.clone(), None, Box::new(scrut.clone()), Box::new(body)), span: arm.span };
            }
            RawPattern::Ctor { tag, fields, .. } => {
                let mut next = 0;
                for (field, binder) in fields {
                    let at = match field {
                        Some(f) => ctor.surface.iter().position(|p| p.name == *f).ok_or_else(|| {
                            self.error(Code::UnknownSymbol, arm.span, format!("`{name}.{tag}` has no field `{f}`"))
                        })?,
                        None => {
                            next += 1;
                            next - 1
                        }
                    };
                    if at >= n {
                        return Err(self.error(Code::TypeMismatch, arm.span, format!("`{name}.{tag}` has {n} field(s)")));
                    }
                    binders[at] = binder.clone();
                }
            }
        }
        // A hypothesis on a field of another member of the block is at that
        // member's motive, `@Top`; only those on the matched type's own are
        // recursive calls. See Note [Mutual inductive types].
        let recursive: Vec<usize> = (0..n).filter(|&f| ctor.recursive[f].is_some()).collect();
        let hypotheses: Vec<Name> = recursive.iter().map(|f| format!("#ih{f}").into()).collect();
        let rec = Recursion {
            global: &ctx.item,
            params,
            scrut: scrut_level,
            indices,
            fields: recursive
                .iter()
                .zip(&hypotheses)
                .filter(|(f, _)| &*binders[**f] != "_" && ctor.recursive[**f] == Some(position))
                .map(|(f, h)| (binders[*f].clone(), h.clone()))
                .collect(),
        };
        let mut shadow: Vec<Name> = binders.iter().filter(|b| &***b != "_").cloned().collect();
        let body = self.structural(&body, &rec, &mut shadow)?;
        let lam = |x: &Name, b: Raw| Raw { kind: RawKind::Lam(x.clone(), None, Box::new(b)), span };
        let body = hypotheses.iter().rev().fold(body, |b, h| lam(h, b));
        Ok(binders.iter().rev().fold(body, |b, x| lam(x, b)))
    }

    /// `raw` with each structural call of the global being defined replaced
    /// by its hypothesis, and any other mention of it an error. `shadow`
    /// holds the names bound since the match, the arm's fields first.
    fn structural(&self, raw: &Raw, rec: &Recursion, shadow: &mut Vec<Name>) -> Result<Raw> {
        let here = |kind: RawKind| -> Result<Raw> { Ok(Raw { kind, span: raw.span }) };
        let bound = |shadow: &Vec<Name>, n: &Name| shadow.contains(n);
        let global_here = !bound(shadow, rec.global) && !rec.params.contains(rec.global);
        if global_here {
            let mut args = Vec::new();
            let mut head = raw;
            while let RawKind::App(f, a) = &head.kind {
                args.push(&**a);
                head = f;
            }
            if let RawKind::Var(v, _) = &head.kind {
                if v == rec.global {
                    args.reverse();
                    return match self.hypothesis(&args, rec, shadow) {
                        Some(h) => here(RawKind::Var(h, Vec::new())),
                        None => Err(self
                            .error(Code::Unsupported, raw.span, format!("`{}` calls itself other than on a field of the matched value", rec.global))
                            .with_note(
                                "the kernel has no general recursion: a recursive call passes the parameters on \
                                 and a recursive field of the constructor matched where the matched value stood",
                            )),
                    };
                }
            }
        }
        let go = |r: &Raw, shadow: &mut Vec<Name>| self.structural(r, rec, shadow).map(Box::new);
        let under = |this: &Self, r: &Raw, shadow: &mut Vec<Name>, x: &Name| {
            shadow.push(x.clone());
            let out = this.structural(r, rec, shadow).map(Box::new);
            shadow.pop();
            out
        };
        match &raw.kind {
            RawKind::Var(..) | RawKind::Sort(_) | RawKind::Hole | RawKind::Nat(_) => Ok(raw.clone()),
            RawKind::Pi(x, a, b) => here(RawKind::Pi(x.clone(), go(a, shadow)?, under(self, b, shadow, x)?)),
            RawKind::Sigma(x, a, b) => here(RawKind::Sigma(x.clone(), go(a, shadow)?, under(self, b, shadow, x)?)),
            RawKind::Lam(x, ann, b) => {
                let ann = match ann {
                    Some(a) => Some(go(a, shadow)?),
                    None => None,
                };
                here(RawKind::Lam(x.clone(), ann, under(self, b, shadow, x)?))
            }
            RawKind::Let(x, ann, v, b) => {
                let ann = match ann {
                    Some(a) => Some(go(a, shadow)?),
                    None => None,
                };
                here(RawKind::Let(x.clone(), ann, go(v, shadow)?, under(self, b, shadow, x)?))
            }
            RawKind::App(f, a) => here(RawKind::App(go(f, shadow)?, go(a, shadow)?)),
            RawKind::Ann(e, t) => here(RawKind::Ann(go(e, shadow)?, go(t, shadow)?)),
            RawKind::Prim(p, args) => here(RawKind::Prim(*p, args.iter().map(|a| go(a, shadow).map(|b| *b)).collect::<Result<_>>()?)),
            RawKind::Tuple(a, b) => here(RawKind::Tuple(go(a, shadow)?, go(b, shadow)?)),
            RawKind::Fst(e) => here(RawKind::Fst(go(e, shadow)?)),
            RawKind::Snd(e) => here(RawKind::Snd(go(e, shadow)?)),
            RawKind::Field(e, f) => here(RawKind::Field(go(e, shadow)?, f.clone())),
            RawKind::Eq(a, b) => here(RawKind::Eq(go(a, shadow)?, go(b, shadow)?)),
            RawKind::Ctor { data, tag, fields } => here(RawKind::Ctor {
                data: data.clone(),
                tag: tag.clone(),
                fields: fields.iter().map(|(n, e)| Ok((n.clone(), *go(e, shadow)?))).collect::<Result<_>>()?,
            }),
            RawKind::Operator(op, args) => {
                here(RawKind::Operator(op.clone(), args.iter().map(|a| go(a, shadow).map(|b| *b)).collect::<Result<_>>()?))
            }
            RawKind::If(c, a, b) => here(RawKind::If(go(c, shadow)?, go(a, shadow)?, go(b, shadow)?)),
            RawKind::Match(s, arms) => {
                let s = go(s, shadow)?;
                let arms = arms
                    .iter()
                    .map(|arm| {
                        let names: Vec<Name> = match &arm.pattern {
                            RawPattern::Any(x) => x.iter().cloned().collect(),
                            RawPattern::Ctor { fields, .. } => fields.iter().map(|(_, b)| b.clone()).collect(),
                        };
                        let depth = shadow.len();
                        shadow.extend(names);
                        let body = self.structural(&arm.body, rec, shadow);
                        shadow.truncate(depth);
                        Ok(RawArm { pattern: arm.pattern.clone(), body: body?, span: arm.span })
                    })
                    .collect::<Result<_>>()?;
                here(RawKind::Match(s, arms))
            }
        }
    }

    /// The hypothesis a call `f args` stands for, if it is structural.
    fn hypothesis(&self, args: &[&Raw], rec: &Recursion, shadow: &[Name]) -> Option<Name> {
        if args.len() != rec.params.len() {
            return None;
        }
        let mut found = None;
        for (i, a) in args.iter().enumerate() {
            let var = match &a.kind {
                RawKind::Var(v, levels) if levels.is_empty() => Some(v),
                _ => None,
            };
            if Some(i) == rec.scrut {
                let v = var?;
                let (binder, h) = rec.fields.iter().find(|(b, _)| b == v)?;
                // Only the field binder itself: bound again since, it is not the field.
                if shadow.iter().filter(|s| *s == binder).count() != 1 {
                    return None;
                }
                found = Some(h.clone());
            } else if rec.indices.contains(&i) || matches!(a.kind, RawKind::Hole) {
            } else if var != Some(&rec.params[i]) || shadow.contains(&rec.params[i]) {
                return None;
            }
        }
        found
    }
}
