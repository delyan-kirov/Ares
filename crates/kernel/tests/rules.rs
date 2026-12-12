//! A test for every rule in the theory ledger (issue #484): each calls
//! `applies` on a script where the rule fires and `blocked` on a near miss
//! where it must not. `tests/ledger.rs` fails when an implemented rule has
//! no test tagged with its name here.

use kernel::check::Items;
use kernel::syntax::{item_mentions, parse_script, Item, ItemBody, Raw, RawKind};
use kernel::term::Name;
use kernel::{normal_form, Signature};

/// Shared definitions, checked before every case.
const PRELUDE: &str = r"$ @mod RULE
$ Nat : @Type 1 = @union Zero: {}, Succ: Nat
$ Bool : @Type 1 = @union False: {}, True: {}
$ List : &{u: @l} -> (a: @Type (u + 1)) -> @Type (u + 1) = @union Nil: {}, Cons: {h: a, t: List &{.u = u} a}
$ add : Nat -> Nat -> Nat = \m n => Nat.elim &{.m = 1} (\_ => Nat) n (\_ r => Nat.Succ.{ r }) m
$ two : Nat = Nat.Succ.{ Nat.Succ.{ Nat.Zero } }
$ four : Nat = Nat.Succ.{ Nat.Succ.{ Nat.Succ.{ Nat.Succ.{ Nat.Zero } } } }
$ P : Nat -> @Type 1 = @axiom
$ not : Bool -> Bool = \b => Bool.elim &{.m = 1} (\_ => Bool) Bool.True Bool.False b
$ even : Nat -> Bool = \n => Nat.elim &{.m = 1} (\_ => Nat -> Bool) (\_ => Bool.True) (\_ r _ => not (r Nat.Zero)) n Nat.Zero
$ R : Nat -> Nat -> @Type 0 = \m n => even m ~ even n
$ Parity : @Type 1 = @Quot Nat R (\x => @refl (even x)) (\x y e => @transp (even x) (\b => b ~ even x) (@refl (even x)) (even y) e) (\x y z e f => @transp (even y) (\b => even x ~ b) e (even z) f)
$ class : Nat -> Parity = \n => @qin n
$ parity : Parity -> Bool = \q => @qelim (\_ => Bool) even (\x y e => e) q
";

/// `src` checked as `check_script` checks it, with the globals `Eff` and
/// `Comp` renamed to the elaborator's effect formers `@Eff` and `@Comp`,
/// and `Seq` and `Loc` to its builtin formers `@Vec` and `@TVar`, which a
/// script cannot name.
fn check(src: &str) -> utilities::Result<Signature> {
    check_reaching(src, &[])
}

/// `check`, with each label of `reach` recorded, once declared, as reaching
/// the declared types named beside it, as the elaborator records an effect's
/// operations.
fn check_reaching(src: &str, reach: &[(&str, &[&str])]) -> utilities::Result<Signature> {
    let mut items = parse_script(src)?;
    for item in &mut items {
        item.name = effect_former(&item.name);
        rename(&mut item.ty);
        match &mut item.body {
            ItemBody::Definition(b) => rename(b),
            ItemBody::Axiom => {}
            ItemBody::Data(ctors) => {
                for c in ctors {
                    c.fields.iter_mut().for_each(|(_, t)| rename(t));
                    c.result.iter_mut().for_each(rename);
                }
            }
        }
    }
    let data = |item: &Item| matches!(item.body, ItemBody::Data(_));
    let mut checked = Items::new(src);
    let mut i = 0;
    while i < items.len() {
        let mut end = i + 1;
        while data(&items[i]) && end < items.len() && data(&items[end]) && items[i..end].iter().any(|it| item_mentions(it, &items[end].name)) {
            end += 1;
        }
        checked.check_block(&items[i..end])?;
        for item in &items[i..end] {
            if let Some((label, names)) = reach.iter().find(|(l, _)| **l == *item.name) {
                checked.set_label_reach(label, names.iter().map(|n| Name::from(*n)).collect());
            }
        }
        i = end;
    }
    Ok(checked.finish())
}

fn effect_former(name: &Name) -> Name {
    match &**name {
        "Eff" => "@Eff".into(),
        "Comp" => "@Comp".into(),
        "Seq" => "@Vec".into(),
        "Loc" => "@TVar".into(),
        _ => name.clone(),
    }
}

fn rename(r: &mut Raw) {
    match &mut r.kind {
        RawKind::Var(n, _) => *n = effect_former(n),
        RawKind::Sort(_) | RawKind::Hole | RawKind::Nat(_) => {}
        RawKind::Pi(_, a, b) | RawKind::Sigma(_, a, b) | RawKind::App(a, b) | RawKind::Ann(a, b) | RawKind::Tuple(a, b) | RawKind::Eq(a, b) => {
            rename(a);
            rename(b);
        }
        RawKind::Lam(_, ann, b) => {
            ann.iter_mut().for_each(|a| rename(a));
            rename(b);
        }
        RawKind::Let(_, ann, v, b) => {
            ann.iter_mut().for_each(|a| rename(a));
            rename(v);
            rename(b);
        }
        RawKind::Fst(e) | RawKind::Snd(e) | RawKind::Field(e, _) => rename(e),
        RawKind::Prim(_, args) | RawKind::Operator(_, args) => args.iter_mut().for_each(rename),
        RawKind::Ctor { fields, .. } => fields.iter_mut().for_each(|(_, a)| rename(a)),
        RawKind::If(c, a, b) => {
            rename(c);
            rename(a);
            rename(b);
        }
        RawKind::Match(s, arms) => {
            rename(s);
            arms.iter_mut().for_each(|a| rename(&mut a.body));
        }
    }
}

/// The prelude and `src` check; the signature, to read normal forms from.
fn applies(src: &str) -> Signature {
    let all = format!("{PRELUDE}{src}");
    match check(&all) {
        Ok(sig) => {
            kernel::recheck(&sig).unwrap_or_else(|e| panic!("does not re-check: {e}"));
            sig
        }
        Err(e) => panic!("rejected:\n{}", e.render(&all, "RULE.ares")),
    }
}

/// The prelude checks, `src` does not, and the error mentions `needle`.
fn blocked(src: &str, needle: &str) {
    let all = format!("{PRELUDE}{src}");
    match check(&all) {
        Ok(_) => panic!("accepted, expected an error containing `{needle}`:\n{src}"),
        Err(e) => {
            let shown = e.render(&all, "RULE.ares");
            assert!(shown.contains(needle), "error does not mention `{needle}`:\n{shown}");
        }
    }
}

fn normal(sig: &Signature, name: &str) -> String {
    normal_form(sig, name).expect("a definition")
}

// ## Universes and functions

// Test [Univ]
#[test]
fn univ() {
    applies("$ u : @Type 2 = @Type 1\n$ o : @Type 1 = @Type 0\n");
    blocked("$ u : @Type 1 = @Type 1\n", "expected `@Type 1`, found `@Type 2`");
}

// Test [Level-Polymorphism]
#[test]
fn level_polymorphism() {
    applies("$ id : &{u: @l} -> (t: @Type u) -> t -> t = \\x => x\n$ n : Nat = id &{.u = 1} Nat Nat.Zero\n");
    // A level left out is inferred from the types around the use.
    applies("$ id : &{u: @l} -> (t: @Type u) -> t -> t = \\x => x\n$ n : Nat = id Nat Nat.Zero\n");
    blocked("$ id : &{u: @l} -> (t: @Type u) -> t -> t = \\x => x\n$ n : @Type 1 = id\n", "cannot infer level `u` of `id`");
}

// Test [Pi-Form]
#[test]
fn pi_form() {
    applies("$ F : @Type 2 = @Type 1 -> Nat\n$ G : @Type 0 = (a: @Type 0) -> a\n");
    blocked("$ F : @Type 1 = @Type 1 -> Nat\n", "expected `@Type 1`, found `@Type 2`");
}

// Test [Fun]
#[test]
fn fun() {
    applies("$ f : Nat -> Nat = \\n => Nat.Succ.{ n }\n");
    blocked("$ f : Nat = \\(n: Nat) => n\n", "expected `Nat`, found `Nat -> Nat`");
}

// Test [App]
#[test]
fn app() {
    applies("$ n : Nat = add two Nat.Zero\n");
    blocked("$ n : Nat = add Bool.True Nat.Zero\n", "expected `Nat`, found `Bool`");
}

// Test [Beta]
#[test]
fn beta() {
    applies("$ p : P Nat.Succ.{ Nat.Zero } = @axiom\n$ q : P ((\\(n: Nat) => Nat.Succ.{ n }) Nat.Zero) = p\n");
    blocked("$ p : P Nat.Succ.{ Nat.Zero } = @axiom\n$ q : P ((\\(n: Nat) => n) Nat.Zero) = p\n", "expected `P Nat.Zero`");
}

// Test [Eta-Pi]
#[test]
fn eta_pi() {
    applies("$ f : Nat -> Nat = @axiom\n$ Q : (Nat -> Nat) -> @Type 1 = @axiom\n$ p : Q f = @axiom\n$ q : Q (\\n => f n) = p\n");
    blocked("$ f : Nat -> Nat = @axiom\n$ Q : (Nat -> Nat) -> @Type 1 = @axiom\n$ p : Q f = @axiom\n$ q : Q (\\n => f Nat.Zero) = p\n", "expected `Q");
}

// Test [Let]
#[test]
fn let_() {
    applies("$ p : P Nat.Succ.{ Nat.Zero } = @axiom\n$ q : P (let n: Nat = Nat.Zero in Nat.Succ.{ n }) = p\n");
    blocked("$ p : P Nat.Succ.{ Nat.Zero } = @axiom\n$ q : P (let n: Nat = Nat.Zero in n) = p\n", "expected `P Nat.Zero`");
}

// Test [Proof-Irrelevance]
#[test]
fn proof_irrelevance() {
    let proofs = "$ a : A = @axiom\n$ b : A = @axiom\n$ Q : A -> @Type 1 = @axiom\n$ q : Q a = @axiom\n$ r : Q b = q\n";
    applies(&format!("$ A : @Type 0 = @axiom\n{proofs}"));
    blocked(&format!("$ A : @Type 1 = @axiom\n{proofs}"), "expected `Q b`, found `Q a`");
}

// ## Pairs, truth and falsity

// Test [Sigma-Form]
#[test]
fn sigma_form() {
    applies("$ S : @Type 1 = {Nat, Nat}\n$ E : @Type 0 = {@Top, @Top}\n");
    blocked("$ S : @Type 1 = {@Type 1, Nat}\n", "expected `@Type 1`, found `@Type 2`");
}

// Test [Sigma-Pair]
#[test]
fn sigma_pair() {
    applies("$ s : {Nat, Nat} = {Nat.Zero, Nat.Succ.{ Nat.Zero }}\n$ p : P Nat.Succ.{ Nat.Zero } = @axiom\n$ q : P s.1 = p\n");
    blocked("$ s : {Nat, Nat} = {Nat.Zero, Nat.Succ.{ Nat.Zero }}\n$ p : P Nat.Succ.{ Nat.Zero } = @axiom\n$ q : P s.0 = p\n", "expected `P Nat.Zero`");
}

// Test [Eta-Sigma]
#[test]
fn eta_sigma() {
    let pair = "$ s : {Nat, Nat} = @axiom\n$ Q : {Nat, Nat} -> @Type 1 = @axiom\n$ p : Q s = @axiom\n";
    applies(&format!("{pair}$ q : Q {{s.0, s.1}} = p\n"));
    blocked(&format!("{pair}$ q : Q {{s.1, s.0}} = p\n"), "expected `Q");
}

// Test [Top]
#[test]
fn top() {
    applies("$ t : @Top = @tt\n");
    blocked("$ t : @Bottom = @tt\n", "expected `@Bottom`, found `@Top`");
}

// Test [Bottom]
#[test]
fn bottom() {
    applies("$ f : @Bottom -> Nat = \\e => (e |> @absurd : Nat)\n");
    blocked("$ f : @Top -> Nat = \\e => (e |> @absurd : Nat)\n", "expected `@Bottom`, found `@Top`");
}

// ## Equality

// Test [Eq-Form]
#[test]
fn eq_form() {
    applies("$ E : @Type 0 = Nat.Zero ~ Nat.Succ.{ Nat.Zero }\n");
    blocked("$ E : @Type 0 = Nat.Zero ~ Bool.True\n", "expected `Nat`, found `Bool`");
    blocked("$ E : @Type 0 = @tt ~ @tt\n", "equality is not formed at the proposition `@Top`");
}

// Test [Eq-Box]
#[test]
fn eq_box() {
    applies("$ t : (u: {Nat, @Top}) -> (v: {Nat, @Top}) -> u.0 ~ v.0 -> u ~ v = \\e => {e, @tt}\n");
    blocked("$ t : (u: {Nat, @Top}) -> (v: {Nat, @Top}) -> u ~ v = {@tt, @tt}\n", "expected `u.0 ~ v.0`, found `@Top`");
}

// Test [Eq-Stuck]
#[test]
fn eq_stuck() {
    let maybe_proofs = "&{u: @l} -> (A: @Type u) -> (a b: A)";
    applies(&format!("$ r : &{{u: @l}} -> (a2: @Type u) -> (a: a2) -> (b: a2) -> a ~ a = @refl a\n"));
    // `@Type u` may be the propositions, but is not known to be.
    blocked(&format!("$ r : &{{u: @l}} -> (a2: @Type u) -> (a: a2) -> (b: a2) -> a ~ b = @tt\n"), "expected `a ~ b`, found `@Top`");
}

// Test [Eq-Data-Stuck]
#[test]
fn eq_data_stuck() {
    applies("$ r : (a: @Type 1) -> List &{.u = 0} a ~ List &{.u = 0} a = @refl (List &{.u = 0} a)\n");
    let lists = "(A B: @Type 1) -> List &{.u = 0} A ~ List &{.u = 0} B";
    blocked(&format!("$ inj : (a: @Type 1) -> (b: @Type 1) -> List &{{.u = 0}} a ~ List &{{.u = 0}} b -> a ~ b = \\e => e\n"), "expected `a ~ b`, found `List &{.u = 0} a ~ List &{.u = 0} b`");
}

// Test [Bool-Reflection]
#[test]
fn bool_reflection() {
    // The kernel prelude's `Bool`, which `<` returns: this script's own
    // `Bool` shadows the name.
    let small = "$ small : (n: @Nat) -> n < 10 -> @Nat = \\p => n\n";
    applies(&format!("{small}$ k : @Nat = small 3 (@refl true)\n"));
    blocked(&format!("{small}$ k : @Nat = small 30 (@refl true)\n"), "expected `@Bottom`, found `@Top`");
    let sig = applies("$ Small : (n: @Nat) -> @Type 0 = n < 10\n$ both : (n: @Nat) -> n < 3 && n > 0 || n == 7 -> @Nat = \\p => n\n");
    assert_eq!(kernel::type_of(&sig, "both").unwrap(), "(n: @Nat) -> (n < 3 && n > 0) || n == 7 -> @Nat");
    // A motive whose body is a boolean returns its proposition.
    applies("$ r : (n: @Nat) -> n == n = @Nat.elim (\\k => k == k) (@refl true) (\\k ih => ih) n\n");
    blocked("$ r : (n: @Nat) -> n < 4 = @refl true\n", "expected `n < 4`, found `@Top`");
    blocked("$ S : (n: @Nat) -> @Type 1 = n < 10\n", "expected `@Type 1`, found `@Type 0`");
    // A script's own boolean type is data, not notation.
    blocked("$ b : Bool.True = @tt\n", "expected a type, found a value of type `Bool`");
}

// Test [Refl]
#[test]
fn refl() {
    applies("$ t : add two two ~ four = @refl four\n");
    blocked("$ t : add two two ~ two = @refl two\n", "expected `@Bottom`");
}

// Test [Transport]
#[test]
fn transport() {
    let pre = "$ Q : Nat -> @Type 0 = @axiom\n";
    applies(&format!("{pre}$ tr : (m: Nat) -> (n: Nat) -> m ~ n -> Q m -> Q n = \\e q => @transp m (\\k => Q k) q n e\n"));
    blocked(&format!("{pre}$ tr : (m: Nat) -> (n: Nat) -> m ~ n -> Q m -> Q n = \\e q => @transp n (\\k => Q k) q m e\n"), "expected `Q n`, found `Q m`");
}

// Test [Cast]
#[test]
fn cast() {
    applies("$ c : (a2: @Type 1) -> (b: @Type 1) -> a2 ~ b -> a2 -> b = \\e a => @cast a2 b e a\n");
    blocked("$ c : (a2: @Type 1) -> (b: @Type 1) -> a2 ~ b -> a2 -> b = \\e a => @cast a2 b @tt a\n", "found `@Top`");
}

// Test [Eq-Fun]
#[test]
fn eq_fun() {
    applies("$ fe : (f: Nat -> Nat) -> (g: Nat -> Nat) -> ((n: Nat) -> f n ~ g n) -> f ~ g = \\h => h\n");
    blocked("$ fe : (f: Nat -> Nat) -> (g: Nat -> Nat) -> f Nat.Zero ~ g Nat.Zero -> f ~ g = \\h => h\n", "found `f Nat.Zero ~ g Nat.Zero`");
}

// Test [Eq-Pair]
#[test]
fn eq_pair() {
    applies("$ t : (a: Nat) -> (b: Nat) -> a ~ b -> ({a, Nat.Zero} : {Nat, Nat}) ~ {b, Nat.Zero} = \\e => {e, @tt}\n");
    blocked("$ t : (a: Nat) -> (b: Nat) -> a ~ b -> ({a, Nat.Zero} : {Nat, Nat}) ~ {b, Nat.Succ.{ Nat.Zero }} = \\e => {e, @tt}\n", "expected `@Bottom`");
}

// Test [Eq-Omega]
#[test]
fn eq_omega() {
    let pre = "$ A : @Type 0 = @axiom\n$ B : @Type 0 = @axiom\n";
    applies(&format!("{pre}$ ext : (A -> B) -> (B -> A) -> A ~ B = \\f g => {{f, g}}\n"));
    blocked(&format!("{pre}$ ext : (A -> B) -> A ~ B = \\f => f\n"), "expected `{A -> B, B -> A}`, found `A -> B`");
}

// Test [Eq-Univ]
#[test]
fn eq_univ() {
    applies("$ t : @Type 1 ~ @Type 1 = @tt\n");
    blocked("$ t : @Type 1 ~ (Nat -> @Type 1) = @tt\n", "expected `@Bottom`, found `@Top`");
}

// Test [Eq-Univ-Neq]
#[test]
fn eq_univ_neq() {
    applies("$ t : Nat ~ (Nat -> Nat) -> @Bottom = \\e => e\n$ l : (@Type 1 -> Nat) ~ (Nat -> @Type 1) -> @Bottom = \\e => e\n");
    blocked("$ t : Nat ~ Nat -> @Bottom = \\e => e\n", "expected `@Bottom`, found `@Top`");
}

// Test [Eq-Pi]
#[test]
fn eq_pi() {
    applies("$ t : (Nat -> Nat) ~ (Nat -> Nat) = {@tt, \\_ => @tt}\n");
    blocked("$ t : (Nat -> Nat) ~ (Nat -> Bool) = {@tt, \\_ => @tt}\n", "expected `@Bottom`, found `@Top`");
}

// Test [Eq-Sigma]
#[test]
fn eq_sigma() {
    applies("$ t : {Nat, Nat} ~ {Nat, Nat} = {@tt, \\_ => @tt}\n");
    blocked("$ t : {Nat, Nat} ~ {Nat, Bool} = {@tt, \\_ => @tt}\n", "expected `@Bottom`, found `@Top`");
}

// Test [Eq-Ctor]
#[test]
fn eq_ctor() {
    applies("$ t : (m: Nat) -> (n: Nat) -> m ~ n -> Nat.Succ.{ m } ~ Nat.Succ.{ n } = \\e => e\n");
    blocked("$ t : Nat.Zero ~ Nat.Succ.{ Nat.Zero } = @tt\n", "expected `@Bottom`, found `@Top`");
}

// Test [Eq-Univ-Data]
#[test]
fn eq_univ_data() {
    applies("$ t : Nat ~ Nat = @tt\n");
    blocked("$ t : Nat ~ Bool = @tt\n", "expected `@Bottom`, found `@Top`");
}

// Test [Data-Eq-Projection]
#[test]
fn data_eq_projection() {
    let lists = "(A B: @Type 1) -> List &{.u = 0} A ~ List &{.u = 0} B";
    let sig = applies(&format!("$ inj : (a: @Type 1) -> (b: @Type 1) -> List &{{.u = 0}} a ~ List &{{.u = 0}} b -> a ~ b = \\e => List.eq_Cons_h &{{.u = 0}} a b e\n"));
    // A projection is part of the theory, not a postulate.
    assert_eq!(kernel::axioms(&sig, "inj"), Some(Vec::new()));
    // Only the field types are equal, not the parameters: `X` is not a field.
    let family = "$ D : (x2: @Type 1 -> @Type 1) -> @Type 1 = @union Mk: {x: x2 Nat}\n";
    applies(&format!("{family}$ f : (x2: @Type 1 -> @Type 1) -> (y: @Type 1 -> @Type 1) -> D x2 ~ D y -> x2 Nat ~ y Nat = \\e => D.eq_Mk_x x2 y e\n"));
    blocked(
        &format!("{family}$ f : (x2: @Type 1 -> @Type 1) -> (y: @Type 1 -> @Type 1) -> D x2 ~ D y -> x2 ~ y = \\e => D.eq_Mk_x x2 y e\n"),
        "expected `(_: @Type 1) -> x2 _ ~ y _`, found `x2 Nat ~ y Nat`",
    );
}

// Test [Eq-Quot-Class]
#[test]
fn eq_quot_class() {
    applies("$ t : class Nat.Zero ~ class two = @tt\n");
    blocked("$ t : class Nat.Zero ~ class Nat.Succ.{ Nat.Zero } = @tt\n", "the claim `R Nat.Zero Nat.Succ.{ Nat.Zero }` computes to `@Bottom`");
}

// Test [Eq-Quot]
#[test]
fn eq_quot() {
    applies("$ t : Parity ~ Parity = {@tt, \\x y => {\\r => r, \\r => r}}\n");
    blocked("$ t : Parity ~ Nat = @tt\n", "expected `@Bottom`, found `@Top`");
}

// ## Cast

// Test [Cast-Pi]
#[test]
fn cast_pi() {
    let sig = applies("$ f : Nat -> Nat = @cast (Nat -> Nat) (Nat -> Nat) {@tt, \\_ => @tt} (\\n => Nat.Succ.{ n })\n");
    assert!(normal(&sig, "f").starts_with('\\'), "{}", normal(&sig, "f"));
    blocked("$ f : Nat -> Nat = @cast (Nat -> Nat) (Nat -> Bool) {@tt, \\_ => @tt} (\\n => Nat.Succ.{ n })\n", "expected `@Bottom`, found `@Top`");
}

// Test [Cast-Sigma]
#[test]
fn cast_sigma() {
    let sig = applies("$ s : {Nat, Nat} = @cast {Nat, Nat} {Nat, Nat} {@tt, \\_ => @tt} {Nat.Zero, two}\n");
    assert_eq!(normal(&sig, "s"), "{Nat.Zero, Nat.Succ.{ Nat.Succ.{ Nat.Zero } }}");
    blocked("$ s : {Nat, Nat} = @cast {Nat, Nat} {Nat, Bool} {@tt, \\_ => @tt} {Nat.Zero, two}\n", "expected `@Bottom`, found `@Top`");
}

// Test [Cast-Univ]
#[test]
fn cast_univ() {
    let sig = applies("$ T : @Type 1 = @cast (@Type 1) (@Type 1) @tt Nat\n$ n : T = Nat.Zero\n");
    assert_eq!(normal(&sig, "T"), "Nat");
    blocked("$ T : @Type 1 = @cast (@Type 1) (@Type 1) @tt Nat\n$ n : T = Bool.True\n", "the expected type computes to `Nat`");
}

// Test [Cast-Ctor]
#[test]
fn cast_ctor() {
    let sig = applies("$ n : Nat = @cast Nat Nat @tt Nat.Succ.{ Nat.Zero }\n");
    assert_eq!(normal(&sig, "n"), "Nat.Succ.{ Nat.Zero }");
    blocked("$ n : Nat = @cast Bool Nat @tt Bool.True\n", "expected `@Bottom`, found `@Top`");
}

// Test [Cast-Quot]
#[test]
fn cast_quot() {
    let sig = applies("$ e : Parity ~ Parity = @axiom\n$ c : Parity = @cast Parity Parity e (class Nat.Zero)\n");
    assert_eq!(normal(&sig, "c"), "@qin Nat.Zero");
    blocked("$ c : Parity = @cast Nat Parity @tt Nat.Zero\n", "expected `@Bottom`, found `@Top`");
}

// Test [Cast-Refl]
#[test]
fn cast_refl() {
    applies("$ m : Nat = @axiom\n$ e : Nat ~ Nat = @axiom\n$ p : P m = @axiom\n$ q : P (@cast Nat Nat e m) = p\n");
    let pre = "$ A : @Type 1 = @axiom\n$ e : A ~ Nat = @axiom\n$ a : A = @axiom\n$ m : Nat = @axiom\n$ p : P m = @axiom\n";
    blocked(&format!("{pre}$ q : P (@cast A Nat e a) = p\n"), "expected `P (@cast A Nat @irrelevant a)`, found `P m`");
}

// Test [Proof-Witness]
#[test]
fn proof_witness() {
    let sig = applies("$ t : add two two ~ four = @refl four\n");
    assert_eq!(normal(&sig, "t"), "@irrelevant");
    blocked("$ t : add two two ~ two = @refl four\n", "expected `@Bottom`");
}

// ## Inductive types

// Test [Data-Form]
#[test]
fn data_form() {
    applies("$ Tree : @Type 1 = @union Leaf: {}, Node: {Tree, Nat, Tree}\n");
    blocked("$ Big : @Type 1 = @union Mk: @Type 1\n", "too large");
    blocked("$ Yes : @Type 0 = @union Yes: {}\n", "inductive propositions are not supported");
}

// Test [Data-Ctor]
#[test]
fn data_ctor() {
    applies("$ xs : List &{.u = 0} Nat = List.Cons.{ two, List.Nil }\n");
    blocked("$ n : Nat = Nat.Succ.{ Bool.True }\n", "expected `Nat`, found `Bool`");
}

// Test [Data-Elim]
#[test]
fn data_elim() {
    applies("$ pred : Nat -> Nat = \\n => Nat.elim &{.m = 1} (\\_ => Nat) Nat.Zero (\\k _ => k) n\n");
    blocked("$ pred : Nat -> Nat = \\n => Nat.elim &{.m = 1} (\\_ => Nat) Nat.Zero (\\k => k) n\n", "expected `Nat -> Nat`, found `Nat`");
}

// Test [Data-Ford]
#[test]
fn data_ford() {
    let vec = r"
$ Vec : (a: @Type 1) -> (n: Nat) -> @Type 1 = @union Vnil: {} -> Vec a Nat.Zero, Vcons: {m: Nat, h: a, t: Vec a m} -> Vec a Nat.Succ.{ m }
$ vlength : (a: @Type 1) -> (n: Nat) -> Vec a n -> Nat = \v => Vec.elim &{.m = 1} a (\_ _ => Nat) Nat.Zero (\m h t r => Nat.Succ.{ r }) n v
";
    let sig = applies(&format!("{vec}$ one : Vec Nat Nat.Succ.{{ Nat.Zero }} = Vec.Vcons.{{ Nat.Zero, two, (Vec.Vnil : Vec Nat Nat.Zero) }}\n$ n : Nat = vlength Nat Nat.Succ.{{ Nat.Zero }} one\n"));
    assert_eq!(normal(&sig, "n"), "Nat.Succ.{ Nat.Zero }");
    blocked(&format!("{vec}$ bad : Vec Nat Nat.Succ.{{ Nat.Zero }} = (Vec.Vnil : Vec Nat Nat.Zero)\n"), "expected `Vec Nat Nat.Succ.{ Nat.Zero }`, found `Vec Nat Nat.Zero`");
}

// Test [Data-Iota]
#[test]
fn data_iota() {
    applies("$ p : P (add two two) = @axiom\n$ q : P four = p\n");
    blocked("$ p : P (add two two) = @axiom\n$ q : P two = p\n", "expected `P two`, found `P (add two two)`");
}

// Test [Nat-Literal]
#[test]
fn nat_literal() {
    // Arithmetic on numerals computes on their numbers, however large.
    applies("$ m : 1000000 * 1000000 ~ 1000000000000 = @refl 1000000000000\n$ l : 123456789 < 123456790 = @refl true\n");
    blocked("$ m : 1000000 * 1000000 ~ 1000000000001 = @refl 1000000000000\n", "expected `@Bottom`, found `@Top`");
    // A numeral is its constructor chain, to a constructor and a recursor.
    applies("$ s : @Nat.Succ.{ 41 } ~ 42 = @refl 42\n$ z : @Nat.Zero ~ 0 = @refl 0\n");
    blocked("$ s : @Nat.Succ.{ 41 } ~ 41 = @refl 41\n", "expected `@Bottom`, found `@Top`");
    let sig = applies("$ d : @Nat = @Nat.elim (\\_ => @Nat) 0 (\\_ r => r + 2) 300\n$ t : (n: @Nat) -> n + 3 ~ @Nat.Succ.{ n + 2 } = @refl (n + 3)\n");
    assert_eq!(normal(&sig, "d"), "600");
    // `-` stops at zero.
    applies("$ m : 7 - 9 ~ 0 = @refl 0\n");
    blocked("$ m : 9 - 7 ~ 0 = @refl 0\n", "expected `@Bottom`, found `@Top`");
}

// Test [Data-Mutual]
#[test]
fn data_mutual() {
    // Rose trees as a mutual block, and their size through both recursors.
    let rose = r"
$ Tree : @Type 1 = @union Node: Forest
$ Forest : @Type 1 = @union Nil: {}, Cons: {t: Tree, f: Forest}
$ size : Tree -> Nat = \t => Tree.elim &{.m = 1, .m2 = 1} (\_ => Nat) (\_ => Nat) (\_ n => Nat.Succ.{ n }) Nat.Zero (\_ _ m n => add m n) t
$ leaf : Tree = Tree.Node.{ Forest.Nil }
";
    let sig = applies(&format!("{rose}$ n : Nat = size Tree.Node.{{ Forest.Cons.{{ leaf, Forest.Cons.{{ leaf, Forest.Nil }} }} }}\n"));
    assert_eq!(normal(&sig, "n"), "Nat.Succ.{ Nat.Succ.{ Nat.Succ.{ Nat.Zero } } }");
    // A member in the domain of another's field is not strictly positive.
    blocked("$ A : @Type 1 = @union Mk: {b: B -> A}\n$ B : @Type 1 = @union Mk: {a: A}\n", "may only occur as the result of a field");
}

// Test [Positivity-Restricted]
#[test]
fn positivity_restricted() {
    applies("$ Rose : @Type 1 = @union Leaf: {}, Node: {Rose, Rose}\n");
    blocked("$ Bad : @Type 1 = @union Mk: {Bad -> Bad}\n", "may only occur as the result of a field");
    blocked("$ Nest : @Type 1 = @union Mk: List &{.u = 0} (Nest -> Nat)\n", "holds its parameter other than as the result of a field's type");
}

// Test [Positivity-Eff]
#[test]
fn positivity_eff() {
    // The elaborator's effect formers, as `row_type` emits them.
    let effects = r"
$ Label : @Type 1 = @axiom
$ Row : @Type 1 = @union Empty: {}, Extend: {l: Label, r: Row}
$ Eff : &{u: @l} -> Row -> @Type (u + 1) -> @Type (u + 1) = @axiom
$ Comp : &{u: @l} -> Row -> @Type (u + 1) -> @Type (u + 1) = \r b => r |> \ | Row.Empty => b | Row.Extend.{ _, _ } => Eff &{.u = u} r b
$ Io : Label = @axiom
$ io : Row = Row.Extend.{ Io, Row.Empty }
";
    // A stream whose next element takes effects to reach, at a row that is
    // a parameter and at a closed one. The field has no induction
    // hypothesis, so a fold over it sees the computation alone.
    let stream = r"
$ Pull : (e: Row) -> @Type 1 = @union Done: {}, More: {n: Nat, k: Bool -> Comp &{.u = 0} e (Pull e)}
$ Feed : @Type 1 = @union Stop: {}, Go: Eff &{.u = 0} io Feed
$ head : (e: Row) -> Pull e -> Nat = \p => Pull.elim &{.m = 1} e (\_ => Nat) Nat.Zero (\n k => n) p
$ one : Nat = head Row.Empty (Pull.More.{ Nat.Succ.{ Nat.Zero }, \_ => Pull.Done })
";
    let sig = applies(&format!("{effects}{stream}"));
    assert_eq!(normal(&sig, "one"), "Nat.Succ.{ Nat.Zero }");
    // A row that mentions the type, a domain that does, a result that is not
    // the type at its own parameters, and a former of the script's own.
    let refused = [
        "$ L : @Type 1 -> Label = @axiom\n$ Bad : @Type 1 = @union Mk: {k: Nat -> Comp &{.u = 0} (Row.Extend.{ L Bad, Row.Empty }) Bad}\n",
        "$ Bad : @Type 1 = @union Mk: {k: Bad -> Comp &{.u = 0} io Bad}\n",
        "$ Bad : @Type 1 = @union Mk: {k: Comp &{.u = 0} io (Bad -> Nat)}\n",
        "$ Mine : Row -> @Type 1 -> @Type 1 = \\r b => b -> Nat\n$ Bad : @Type 1 = @union Mk: {k: Mine io Bad}\n",
    ];
    for src in refused {
        blocked(&format!("{effects}{src}"), "may only occur as the result of a field's type or of a computation");
    }
    // A label whose operations reach the type: the launcher's `Scan` once
    // resumed in `Ui`, whose `model` returns the `Model` that holds a `Scan`.
    // The row's term does not mention `Scan`; the label's recorded reach does.
    let scan = "$ Ui : Label = @axiom\n$ Scan : @Type 1 = @union Done: {}, Paused: {k: Bool -> Comp &{.u = 0} (Row.Extend.{ Ui, Row.Empty }) Scan}\n";
    let all = format!("{PRELUDE}{effects}{scan}");
    match check_reaching(&all, &[("Ui", &["Scan", "Model"])]) {
        Ok(_) => panic!("accepted a row whose label reaches the type"),
        Err(e) => assert!(e.render(&all, "RULE.ares").contains("of a computation whose effects do not mention it")),
    }
    let sig = check_reaching(&all, &[("Ui", &["Model"])]).unwrap_or_else(|e| panic!("rejected:\n{}", e.render(&all, "RULE.ares")));
    kernel::recheck(&sig).unwrap_or_else(|e| panic!("does not re-check: {e}"));
}

// Test [Positivity-Former]
#[test]
fn positivity_former() {
    // The builtin container `@Vec` and location `@TVar`, as the elaborator
    // postulates them.
    let formers = r"
$ Seq : &{u: @l} -> @Type (u + 1) -> @Type (u + 1) = @axiom
$ Loc : &{u: @l} -> @Type (u + 1) -> @Type (u + 1) = @axiom
$ Opt : (a: @Type 1) -> @Type 1 = @union None: {}, Some: a
";
    // A type in a container, in a pair nested in a list, in a pair beside a
    // declared type that holds it, and in a location wherever it is there:
    // each a plain field.
    let accepted = r"
$ Json : @Type 1 = @union Num: Nat, Arr: Seq &{.u = 0} Json, Obj: List &{.u = 0} {Nat, Json}, Both: {n: Nat, p: {Nat, Opt Json}}
$ Node : @Type 1 = @union Mk: {value: Nat, next: Loc &{.u = 0} (Opt Node -> Nat)}
$ leaf : Json = Json.Both.{ two, {two, Opt.Some.{ Json.Num.{ four } }} }
";
    applies(&format!("{formers}{accepted}"));
    // A type to the left of an arrow in a container or a pair, in a declared
    // type that holds its argument so, and under a former of the script's
    // own that is not a builtin one.
    let refused = [
        "$ Bad : @Type 1 = @union Mk: Seq &{.u = 0} (Bad -> Nat)\n",
        "$ Bad : @Type 1 = @union Mk: {p: {Bad -> Nat, Nat}}\n",
        "$ F : (a: @Type 1) -> @Type 1 = @union Mk: a -> Nat\n$ Bad : @Type 1 = @union Mk: {p: {Nat, F Bad}}\n",
        "$ Box : @Type 1 -> @Type 1 = @axiom\n$ Bad : @Type 1 = @union Mk: Box Bad\n",
    ];
    for src in refused {
        blocked(&format!("{formers}{src}"), "may only occur as the result of a field's type");
    }
}

// Test [Effect-Postulates]
#[test]
fn effect_postulates() {
    // `pure` as the elaborator defines it: the value itself at the empty
    // row, a postulate over `@Eff` at any other. `eff_pure` takes `@Top`
    // first, so its signature binds nothing and its body is `@axiom`.
    let effects = r"
$ Label : @Type 1 = @axiom
$ Row : @Type 1 = @union Empty: {}, Extend: {l: Label, r: Row}
$ Eff : &{u: @l} -> Row -> @Type (u + 1) -> @Type (u + 1) = @axiom
$ Comp : &{u: @l} -> Row -> @Type (u + 1) -> @Type (u + 1) = \r b => r |> \ | Row.Empty => b | Row.Extend.{ _, _ } => Eff &{.u = u} r b
$ Io : Label = @axiom
$ io : Row = Row.Extend.{ Io, Row.Empty }
$ eff_pure : &{u: @l} -> @Top -> (r: Row) -> (a: @Type (u + 1)) -> a -> Eff &{.u = u} r a = @axiom
$ pure : &{u: @l} -> (r: Row) -> (a: @Type (u + 1)) -> a -> Comp &{.u = u} r a = r |> \ | Row.Empty => (\x => x) | Row.Extend.{ l, s } => eff_pure &{.u = u} @tt (Row.Extend.{ l, s }) a
";
    let sig = applies(&format!("{effects}$ p : Nat = pure Row.Empty Nat Nat.Zero\n$ q : Comp &{{.u = 0}} io Nat = pure io Nat Nat.Zero\n"));
    assert_eq!(normal(&sig, "p"), "Nat.Zero");
    // A computation that performs effects is not its value.
    blocked(&format!("{effects}$ q : Nat = pure io Nat Nat.Zero\n"), "expected `Nat`");
}

// Test [Positivity-Branching]
#[test]
fn positivity_branching() {
    // A countable ordinal and the length of its leftmost branch.
    let ord = r"
$ Ord : @Type 1 = @union Oz: {}, Os: Ord, Lim: {f: Nat -> Ord}
$ left : Ord -> Nat = \o => Ord.elim &{.m = 1} (\_ => Nat) Nat.Zero (\_ r => Nat.Succ.{ r }) (\_ r => Nat.Succ.{ r Nat.Zero }) o
$ n : Nat = left Ord.Lim.{ \k => Nat.elim &{.m = 1} (\_ => Ord) Ord.Oz (\_ r => Ord.Os.{ r }) k }
";
    let sig = applies(ord);
    assert_eq!(normal(&sig, "n"), "Nat.Succ.{ Nat.Zero }");
    // A W-type: the branching depends on an earlier field.
    let w = r"
$ W : (a2: @Type 1) -> (b: a2 -> @Type 1) -> @Type 1 = @union Sup: {a: a2, f: b a -> W a2 b}
$ size : (a2: @Type 1) -> (b: a2 -> @Type 1) -> W a2 b -> Nat = \w => W.elim &{.m = 1} a2 b (\_ => Nat) (\a f r => Nat.Succ.{ Nat.Zero }) w
";
    applies(w);
    // An index that depends on the branch.
    let indexed = r"
$ T : (n: Nat) -> @Type 1 = @union Tl: {m: Nat} -> T m, Tn: {f: (k: Nat) -> T k} -> T Nat.Zero
$ depth : (n: Nat) -> T n -> Nat = \t => T.elim &{.m = 1} (\_ _ => Nat) (\_ => Nat.Zero) (\f r => Nat.Succ.{ r two }) n t
$ d : Nat = depth Nat.Zero T.Tn.{ \k => T.Tl.{ k } }
";
    let sig = applies(indexed);
    assert_eq!(normal(&sig, "d"), "Nat.Succ.{ Nat.Zero }");
    // The hypothesis is a function, not a value.
    blocked(
        &format!("{ord}$ bad : Ord -> Nat = \\o => Ord.elim &{{.m = 1}} (\\_ => Nat) Nat.Zero (\\_ r => Nat.Succ.{{ r }}) (\\_ r => Nat.Succ.{{ r }}) o\n"),
        "expected `Nat`, found `Nat -> Nat`",
    );
    blocked("$ Bad : @Type 1 = @union Mk: {(Bad -> Nat) -> Bad}\n", "may only occur as the result of a field");
    // A nested occurrence may branch too. See Test [Data-Nested].
    applies("$ Branch : @Type 1 = @union Mk: {Nat -> List &{.u = 0} Branch}\n");
}

// Test [Data-Nested]
#[test]
fn data_nested() {
    // A rose tree holds its children in a `List`, and its size goes through
    // the nested occurrence's methods, `List.Nil` and `List.Cons` at `Rose`.
    let rose = r"
$ Rose : @Type 1 = @union Node: {label: Nat, kids: List &{.u = 0} Rose}
$ size : Rose -> Nat = \r => Rose.elim &{.m = 1, .m2 = 1} (\_ => Nat) (\_ => Nat) (\_ _ n => Nat.Succ.{ n }) Nat.Zero (\_ _ a b => add a b) r
$ count : List &{.u = 0} Rose -> Nat = \rs => Rose.elim_1 &{.m = 1, .m2 = 1} (\_ => Nat) (\_ => Nat) (\_ _ n => Nat.Succ.{ n }) Nat.Zero (\_ _ a b => add a b) rs
$ leaf : Rose = Rose.Node.{ Nat.Zero, List.Nil }
";
    let sig = applies(&format!(
        "{rose}$ n : Nat = size Rose.Node.{{ two, List.Cons.{{ leaf, List.Cons.{{ leaf, List.Nil }} }} }}\n$ k : Nat = count (List.Cons.{{ leaf, List.Nil }} : List &{{.u = 0}} Rose)\n"
    ));
    assert_eq!(normal(&sig, "n"), "Nat.Succ.{ Nat.Succ.{ Nat.Succ.{ Nat.Zero } } }");
    assert_eq!(normal(&sig, "k"), "Nat.Succ.{ Nat.Zero }");
    // Nested twice: the inner lists are a nested occurrence found in the outer one's fields.
    applies("$ Grid : @Type 1 = @union Cell: {}, Rows: List &{.u = 0} (List &{.u = 0} Grid)\n");
    // The nested type must hold its parameter strictly positively.
    blocked(
        "$ Pred : (a: @Type 1) -> @Type 1 = @union Mk: {f: a -> Nat}\n$ Bad : @Type 1 = @union Mk: Pred Bad\n",
        "holds its parameter other than as the result of a field's type",
    );
}

// ## Quotients

// Test [Quot-Form]
#[test]
fn quot_form() {
    applies("$ Q : @Type 1 = @Quot Nat (\\x y => @Top) (\\x => @tt) (\\x y e => @tt) (\\x y z e f => @tt)\n");
    blocked("$ Q : @Type 1 = @Quot Nat (\\x y => @Bottom) (\\x => @tt) (\\x y e => e) (\\x y z e f => e)\n", "expected `@Bottom`, found `@Top`");
}

// Test [Quot-Intro]
#[test]
fn quot_intro() {
    applies("$ c : Parity = @qin four\n");
    blocked("$ c : Parity = @qin Bool.True\n", "expected `Nat`, found `Bool`");
}

// Test [Quot-Elim]
#[test]
fn quot_elim() {
    applies("$ flip : Parity -> Bool = \\q => @qelim (\\_ => Bool) (\\n => not (even n)) (\\x y e => @transp (even x) (\\b => not (even x) ~ not b) (@refl (not (even x))) (even y) e) q\n");
    blocked("$ leak : Parity -> Nat = \\q => @qelim (\\_ => Nat) (\\n => n) (\\x y e => e) q\n", "~ y`, found");
}

// Test [Quot-Beta]
#[test]
fn quot_beta() {
    let sig = applies("$ b : Bool = parity (class four)\n");
    assert_eq!(normal(&sig, "b"), "Bool.True");
    blocked("$ q : Parity = @axiom\n$ Q : Bool -> @Type 1 = @axiom\n$ t : Q Bool.True = @axiom\n$ u : Q (parity q) = t\n", "expected `Q (");
}
