//! The frontend's checked modules, elaborated to kernel items and checked
//! again by the kernel (#634, option A: the de Bruijn criterion).
//!
//! The frontend checker stays the one users meet. After it accepts a module,
//! each definition is elaborated to the kernel's input with what the checker
//! decided made explicit, and the kernel checks it. Only the kernel is
//! trusted: a definition the frontend accepts and the kernel rejects is a
//! compiler bug.
//!
//! * A `&{..}` field is an explicit binder. At a use, a field the checker
//!   solves by unification (a type, a size or a row) is what it solved it
//!   to, or a `_`, and the use is ascribed the type the checker inferred for
//!   it (See Note [Solutions read off the use's type]); an instance field is
//!   the instance the checker resolved ([`frontend::Resolved::ctx_args`]).
//!   A `let` or a lambda parameter
//!   written without a type has the checker's too. The arguments of an
//!   effect a row names without them are fields too.
//!   See Note [Effect arguments left to inference].
//! * A union is an inductive type, with its `&` fields leading each
//!   constructor's fields. A struct is a one-constructor inductive, `D.@mk`,
//!   with a global `D.f` per field that projects it, so `e.f` is `D.f ps e`.
//!   Types that use each other are one mutual block.
//!   See Note [Types that recurse through each other].
//! * A match is the kernel's match, which it lowers to the recursor.
//! * An effectful arrow `A -> <r> B` is `A -> @Comp r B`, a computation the
//!   kernel never runs. See Note [Effects as opaque computations].
//!   An effectful body is elaborated into the monad over `@Comp`, and
//!   operations and handlers are postulates (`effects`).
//!   See Note [Effectful code as computations].
//! * An n-tuple is n nested pairs ending in `@Unit`, so `.i` is the first
//!   component after `i` second ones. A record is the nested pairs of its
//!   fields sorted by name, each under its name (`records`).
//!   See Note [Records as nested pairs].
//! * A literal built through a blessed interface (`[a, b]`, a range, a
//!   slice, a numeral of another type) is its instance's field applied to
//!   what the desugarer passes it, the `@Vec` of the elements for a
//!   sequence.
//! * `@Nat` and `@Int` are the kernel prelude's, sizes included, and so are
//!   `Bool`, `true`, `false` and `not`. The other machine types (`@Str`,
//!   `@Float64`, ...) are postulated types, and a string or real literal a
//!   postulated constant of its type.
//!
//! What the kernel cannot yet state is left opaque, with the reason: a
//! definition whose body it cannot read is an axiom at its type (an extern
//! too), and one whose type it cannot read is left out, with every
//! definition that uses it. Each step of #634 shrinks that list. An imported
//! definition is elaborated the same way, and taken as an axiom when its body
//! does not go through: its own module's re-check reports why.
//!
//! General recursion is assumed to terminate (#546): a recursive definition
//! the kernel does not see as structural is a constant at its type, and its
//! body is checked against that type with the constant in scope. A recursive
//! local `let` is lifted to such a constant over the locals it captures.
//! See Note [Recursion assumed to terminate].
//! See Note [Recursive lets lifted].
//!
//! Levels are the checker's: each level variable a definition's type
//! generalises is a level parameter of its own, a declared type is at the
//! closed form of its universe over its parameters' levels, and a
//! type-level function is unfolded at each use.
//! See Note [Levels from the checker].
//!
//! `ares build` and `ares run` re-check every unit once, trusting the units
//! an earlier compile re-checked from the same sources.
//! See Note [Units re-checked before].
//!
//! Entry points: [`recheck_module`], [`recheck_units`].

use std::collections::{BTreeSet, HashMap};

mod effects;
mod patterns;
mod records;
mod tensors;

use effects::RowShape;

use frontend::typing::resolved::CtxVal;
use frontend::typing::types::VarId;
use frontend::typing::unify::levels::ParamLevel;
use frontend::{
    Arm, Ast, Checker, EffectRow, Expr, FieldInit, FieldPat, Homes, Item as AstItem, LamParam, Pattern, Payload, Program, Resolved, SliceSlot, Type,
    TypeNode, UseField,
};
use utilities::{Aol, Code, Diagnostic, Span, StrId};

use crate::check::Items;
use crate::signature::{GlobalId, GlobalKind, Signature};
use crate::syntax::{each_raw_child, Item, ItemBody, LevelArg, Primitive, Raw, RawArm, RawConstructor, RawKind, RawLevel, RawPattern, walk_raw};
use crate::term::Name;

/// One parsed file of the compilation and the checker that checked it. A
/// module in parts has one per part.
pub struct Unit<'c, 'a> {
    pub program: &'c Program,
    pub checker: &'c Checker<'a>,
}

/// Every module of a compilation, as the frontend checked it.
pub struct Compilation<'c, 'a> {
    pub ast: &'a Ast,
    pub units: Vec<Unit<'c, 'a>>,
    pub resolved: &'c Resolved,
}

/// What the kernel made of one module's definitions.
#[derive(Default)]
pub struct Report {
    /// The definitions the kernel checked, bodies included.
    pub checked: Vec<String>,
    /// The definitions the kernel checked, bodies included, with their
    /// recursion assumed to terminate (#546): each is a constant at its type.
    pub assumed: Vec<String>,
    /// The definitions the kernel could not read in full, with why: an axiom
    /// at its type when the body was the problem, left out when the type was.
    pub opaque: Vec<(String, String)>,
    /// The definitions the kernel rejected. The frontend accepted each, so
    /// each is a compiler bug.
    pub rejected: Vec<(String, Diagnostic)>,
    /// What each definition in the kernel's signature holds with.
    pub rests_on: Vec<RestsOn>,
    /// The steps the kernel took ([`crate::steps`]).
    pub steps: u64,
}

/// What a definition holds with (Lean's `#print axioms`): the axioms it
/// rests on and the constants whose recursion it assumes terminates, by
/// their kernel names. The body of such a constant is checked beside it, so
/// what that body rests on counts as well.
/// See Note [The axiom report is complete].
/// See Note [Recursion assumed to terminate].
pub struct RestsOn {
    pub name: String,
    pub axioms: Vec<String>,
    pub assumed: Vec<String>,
}

/// The globals `id` rests on, with the bodies of the constants among them
/// whose recursion is assumed to terminate and what those rest on, and the
/// constants themselves, in declaration order.
/// See Note [Recursion assumed to terminate].
fn rests_on_assuming(sig: &Signature, id: GlobalId) -> (BTreeSet<GlobalId>, Vec<GlobalId>) {
    let (mut all, mut assumed) = (BTreeSet::new(), Vec::new());
    let mut stack = vec![id];
    while let Some(g) = stack.pop() {
        for r in sig.rests_on(g) {
            if !all.insert(r) || !matches!(sig.global(r).kind, GlobalKind::Axiom) {
                continue;
            }
            if let Some(body) = sig.lookup(&format!("{}#body", sig.global(r).name)) {
                assumed.push(r);
                stack.push(body);
            }
        }
    }
    assumed.sort_unstable();
    (all, assumed)
}

/// Elaborate the definitions of the module checked as `units[root]`, with
/// whatever of the other modules they use, and check them with the kernel.
/// `src` is that module's source. With `cut`, every global a definition
/// holds with is checked again in the signature cut down to the globals it
/// rests on, so the axioms reported for it are checked to be all it needs; a
/// failure is a rejection. See Note [The axiom report is complete].
pub fn recheck_module(comp: &Compilation, root: usize, src: &str, cut: bool) -> Report {
    let start = crate::steps();
    let reported = (0..comp.units.len()).map(|u| u == root).collect();
    let mut elab = Elab::new(comp, src, reported, vec![false; comp.units.len()]);
    let mut report = Report::default();
    let held = elab.unit(root, &mut report);
    let sig = elab.items.signature();
    let mut rechecked: HashMap<GlobalId, Option<String>> = HashMap::new();
    for (key, name, global) in held {
        let Some(id) = sig.lookup(&global) else { continue };
        let (all, assumed) = rests_on_assuming(sig, id);
        if cut {
            let failed = all.iter().find_map(|&g| {
                rechecked.entry(g).or_insert_with(|| crate::recheck::recheck_global(sig, g).err().map(|e| e.to_string())).clone()
            });
            if let Some(why) = failed {
                let at = elab.index[&key].2;
                let d = Diagnostic::error(Code::TypeMismatch, at, 0, format!("the kernel's re-check of `{name}` in the globals it rests on fails: {why}"));
                elab.rejected.insert(key, d);
                continue;
            }
        }
        let shown = |g: &GlobalId| sig.global(*g).name.to_string();
        let axioms = all.iter().filter(|g| matches!(sig.global(**g).kind, GlobalKind::Axiom) && !assumed.contains(g)).map(shown).collect();
        let assumed = assumed.iter().map(shown).collect();
        report.rests_on.push(RestsOn { name, axioms, assumed });
    }
    let mut rejected: Vec<_> = elab.rejected.drain().collect();
    rejected.sort_by_key(|((_, n), _)| n.as_str());
    report.rejected = rejected.into_iter().map(|((_, n), d)| (n.to_string(), d)).collect();
    report.steps = crate::steps() - start;
    report
}

/// Elaborate the definitions of every unit not `trusted`, each once, in
/// `order` (dependencies first), and check them with the kernel: what
/// `ares build` and `ares run` do. A trusted unit was re-checked by an
/// earlier compile from the same sources, and a use of one of its
/// definitions takes it as an axiom at its type, unless it returns a type.
/// See Note [Units re-checked before]. One report per unit, empty for a
/// trusted one, with no `rests_on`; each counts the steps taken while its
/// own definitions were elaborated.
pub fn recheck_units(comp: &Compilation, order: &[usize], trusted: &[bool]) -> Vec<Report> {
    let reported = trusted.iter().map(|t| !t).collect();
    let mut elab = Elab::new(comp, "", reported, trusted.to_vec());
    let mut reports: Vec<Report> = comp.units.iter().map(|_| Report::default()).collect();
    for &u in order.iter().filter(|&&u| !trusted[u]) {
        let start = crate::steps();
        elab.unit(u, &mut reports[u]);
        reports[u].steps = crate::steps() - start;
    }
    let mut rejected: Vec<_> = elab.rejected.drain().collect();
    rejected.sort_by_key(|((_, n), _)| n.as_str());
    for (key, d) in rejected {
        reports[elab.index[&key].0].rejected.push((key.1.to_string(), d));
    }
    reports
}

/// The unqualified type and effect names written in `t`, its rows' labels
/// included.
fn ty_names(ast: &Ast, t: Aol<Expr>, out: &mut Vec<StrId>) {
    if let Some((None, name)) = ast.type_con(t) {
        return out.push(name);
    }
    if let Some((a, b)) = ast.size_operands(t) {
        ty_names(ast, a, out);
        return ty_names(ast, b, out);
    }
    match ast.expr(t) {
        Expr::App(a, b) if !ast.lambda_headed(t) => {
            ty_names(ast, *a, out);
            ty_names(ast, *b, out);
        }
        Expr::Arrow { from, effect, to, .. } => {
            ty_names(ast, *from, out);
            ty_names(ast, *to, out);
            for e in effect.iter().flat_map(|r| ast.slice(r.entries)) {
                out.push(e.name);
                for a in ast.slice(e.args) {
                    ty_names(ast, *a, out);
                }
            }
        }
        Expr::Tuple(items) => {
            for i in ast.slice(*items) {
                ty_names(ast, *i, out);
            }
        }
        Expr::RecordType { fields, .. } => {
            for f in ast.slice(*fields) {
                ty_names(ast, f.ty, out);
            }
        }
        _ => {}
    }
}

fn item_name(item: &AstItem) -> Option<StrId> {
    match item {
        AstItem::Def { name, .. }
        | AstItem::Alias { name, .. }
        | AstItem::Struct { name, .. }
        | AstItem::Union { name, .. }
        | AstItem::Effect { name, .. } => Some(*name),
        _ => None,
    }
}

/// A definition: its module and name.
type Key = (StrId, StrId);

/// Why something could not be elaborated, for the report.
type Out<T> = std::result::Result<T, String>;

/// How a use solves a `&` field.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Solved {
    /// A type or a size, which the checker solves by unification: a `_`
    /// at the use, whose type the checker's says.
    Unified,
    /// An instance, which the checker resolved at the use.
    Instance,
    /// A proposition, which the checker proved and erased.
    Proof,
}

enum State {
    Busy,
    Ready(Name),
    Failed(String),
}

/// A declared type, as the kernel has it.
struct Data {
    name: Name,
    /// Each constructor's tag, how many `&` fields lead it, and its payload
    /// fields' names.
    variants: Vec<(StrId, usize, Vec<Option<StrId>>)>,
    /// The least level of the universe it was put in.
    level: u32,
    /// Whether it has indices, which a match refines.
    indexed: bool,
    /// Its parameters' names, `_` for an unnamed one, and its
    /// constructors as given to the kernel: a match on an index that is
    /// not a variable reads their fields and results.
    /// See Note [Matches on indices that are not variables].
    params: Vec<StrId>,
    ctors: Vec<RawConstructor>,
}

/// A declared type's universe, `max(c, level(a) + k, ..)` over the levels
/// of its type parameters.
#[derive(Clone, Debug)]
struct Universe {
    /// `c`, the least level it is at.
    least: u32,
    level: RawLevel,
    /// One level parameter for each type parameter at any level.
    params: Vec<Name>,
}

impl Universe {
    /// Whether two members of a block are at one universe, wherever each
    /// writes it.
    fn same(&self, other: &Universe) -> bool {
        fn level(a: &RawLevel, b: &RawLevel) -> bool {
            match (a, b) {
                (RawLevel::Num(x), RawLevel::Num(y)) => x == y,
                (RawLevel::Name(x, _), RawLevel::Name(y, _)) => x == y,
                (RawLevel::Plus(x, m), RawLevel::Plus(y, n)) => m == n && level(x, y),
                (RawLevel::Max(a1, a2), RawLevel::Max(b1, b2)) | (RawLevel::IMax(a1, a2), RawLevel::IMax(b1, b2)) => level(a1, b1) && level(a2, b2),
                _ => false,
            }
        }
        self.least == other.least && self.params == other.params && level(&self.level, &other.level)
    }
}

/// A declared type, elaborated but not yet given to the kernel.
struct Prepared {
    key: Key,
    span: Span,
    /// Its signature, which ends in a universe the declaration sets.
    ty: Raw,
    params: Vec<StrId>,
    ctors: Vec<RawConstructor>,
    /// The universe its declaration states, or else the least one that holds
    /// its fields.
    stated: Option<u32>,
    least: u32,
    /// Its universe as the checker's closed form gives it, over level
    /// parameters of its own. See Note [Declared types at every level].
    universe: Option<Universe>,
    variants: Vec<(StrId, usize, Vec<Option<StrId>>)>,
    indexed: bool,
    /// A struct's fields, for its projections.
    fields: Option<Vec<StrId>>,
}

// Note [Types that recurse through each other]
//
// Types that mention each other, as `Expr` and `Stmt` do, are one mutual
// block in the kernel. The frontend declares them apart, so the blocks are found while elaborating, as
// Tarjan's algorithm finds strongly connected components: `stack` holds the
// definitions being elaborated, and a type whose fields use a type still on
// it, with only types between them, records that type's position as its
// `low`. A type finished with a `low` below its own position is prepared
// and left `waiting`, its `low` passed to the type below it; the type at
// that `low` is the block's first, and once its own fields are done it
// declares itself with every type prepared since it started. A use of a
// waiting type joins the block too, as a use of a type on the stack does.
// The members share the least universe that holds all of them; one that
// states another is not declared. If the block fails, each member does.
// See Note [Mutual inductive types].

// Note [The checker's types in refining arms]
//
// The checker solves the fields a use leaves out, and the elaboration
// passes its solutions on as ascriptions, `(cons _ _ : @Int -> Vec @Int 2 ->
// Vec @Int 3)`, which the kernel checks. In an arm of a match on an indexed
// family the checker reads the indices refined: in `Expr.Both.{ l, r }` the
// signature's `a` is `{a1, b1}` (Frontend-Index-Refinement), so a type it
// records there says `a` and means `{a1, b1}`. The kernel lowers the match
// to the recursor and checks the arm against the motive at the
// constructor's indices, with `a` unchanged. So no ascription is taken from
// the checker inside such an arm: the kernel's expected type is the
// refined one there.

// Note [Effects as opaque computations]
//
// The kernel stays effect-free (#569): it never runs an effect. A function
// type `A -> <r> B` is `A -> @Comp r B`, where a row is data, `@Row.Empty`
// or `@Row.Extend.{ label, rest }`, each effect a postulated `@Label`
// (applied to its arguments), and
//
//     @Comp r B = B          when r is `@Row.Empty`
//               = @Eff r B   otherwise, a postulated type
//
// by a match on `r`. So a pure arrow is the plain one, an effectful
// computation is a value the kernel cannot look into, and an
// effect-polymorphic function, `&{e: @Row} -> (a -> <e> b) -> ...`, used at
// `e = <>` has the pure type by computation. Rows are unordered in the
// frontend and ordered here: a row keeps the order it is written in, or the
// checker's order. That order survives instantiation, where sorting would
// not: the checker's type for a use of `f : (a -> <Loop | e> b) -> ...` has
// `Loop` ahead of what `e` stands for, as the kernel's type of `f` applied to
// that row has. Two orders of one row meet only where a computation or a
// function passes from one to the other, and a lift relates them there.
// A body that performs effects is a computation in its row, built with the
// monad over `@Comp`.
// See Note [Effectful code as computations].

// Note [Solutions read off the use's type]
//
// The checker solves a use's type, size and row fields by unification and
// records the use's instantiated type, not the solutions. Walking the
// callee's written signature beside that type finds them: where the
// signature says `t`, the type says what `t` is. A field the walk does not
// reach (it appears only under arithmetic, say) is a `_`, and the use is
// ascribed its type, which the kernel matches. A row field must be found:
// the kernel cannot solve `@Comp ?e B ~ B`.

// Note [Effect arguments left to inference]
//
// A row may name an effect without its arguments, `<Async>` for
// `<Async m e>`. The checker gives each argument a fresh variable, which the
// body may solve and the definition's type otherwise generalises, so
// `produce : Chan @Int -> @Int -> <Async> {}` is polymorphic in both. The
// kernel has no variable it does not bind, so such a definition's type is
// read off the checker rather than its signature, and each argument
// variable the type still has is bound as one more field after the `&`
// ones: a type at the level the checker gives it (a level variable is then
// a level parameter of the definition), or a row:
// `(t#0: @Type 1) -> (r#1: @Row) -> Chan @Int -> @Int -> @Comp <Async t#0 r#1> {}`.
// Its body names them as it names the signature's variables. A use solves
// them as it solves the written fields: the definition's type in the checker
// is walked beside the use's type, the rows' entries paired by effect. The
// arguments a signature does write are walked the same way, so `m` in
// `run_async`'s `<Async m e | e>` is read off the use's row too.

/// The kernel's postulated machine types, with their parameters' sorts:
/// `true` a type, `false` a size.
const MACHINE_TYPES: &[(&str, &[bool])] = &[
    ("@Str", &[]),
    ("@Char", &[]),
    ("@Float64", &[]),
    ("@Float32", &[]),
    ("@Int8", &[]),
    ("@Int16", &[]),
    ("@Int32", &[]),
    ("@Int64", &[]),
    ("@Nat8", &[]),
    ("@Nat16", &[]),
    ("@Nat32", &[]),
    ("@Nat64", &[]),
    ("@Ptr", &[]),
    ("@Array", &[]),
    ("@Code", &[]),
    ("@Vec", &[true]),
    ("@Future", &[true]),
    ("@Chan", &[true]),
    ("@TVar", &[true]),
    ("@Tensor", &[false, true]),
];

/// The definitions of CORE that are the kernel prelude's.
const PRELUDE_NAMES: &[(&str, &str)] = &[("Bool", "Bool"), ("true", "true"), ("false", "false"), ("not", "not")];

/// CORE's instances on `@Nat` that are the kernel prelude's operations, so
/// sizes compute in types as the frontend's do. The prelude's naturals are
/// unbounded where `@Nat` wraps (#617); subtraction, which truncates there
/// and wraps here, is left out.
const NAT_INSTANCES: &[(&str, &str)] =
    &[("impl_IAdd_for_nat", "+"), ("impl_IMul_for_nat", "*"), ("impl_IEq_for_nat", "=="), ("impl_IOrd_for_nat", "<")];

/// The operators the kernel prelude defines on `@Nat`, `@Int` and `Bool`.
const PRELUDE_OPERATORS: &[&str] = &["+", "-", "*", "<", ">", "<=", ">=", "==", "!=", "not"];

const CORE: &str = "CORE";
const TARGET: &str = "TARGET";
const ARRAY_ALLOC: &str = "@array_alloc";
const LEFT_OPEN: &str = "a type the checker left open";
const ROW: &str = "@Row";
const LABEL: &str = "@Label";
const EFF: &str = "@Eff";
const COMP: &str = "@Comp";
const UNIT: &str = "@Unit";
const UNIT_VALUE: &str = "@Unit.unit";
const STRUCT_TAG: &str = "@mk";

struct Elab<'c, 'a, 's> {
    comp: &'c Compilation<'c, 'a>,
    /// Per unit, whether its definitions are reported: a rejection or why
    /// one is named is recorded only for these.
    reported: Vec<bool>,
    /// Per unit, whether it is trusted. See Note [Units re-checked before].
    trusted: Vec<bool>,
    items: Items<'s>,
    homes: Vec<Homes>,
    /// Each definition: the unit that declares it and its item.
    index: HashMap<Key, (usize, &'a AstItem, Span)>,
    state: HashMap<Key, State>,
    /// Each definition's `&` fields, in order: the name, and how a use
    /// solves it.
    profiles: HashMap<Key, Vec<(StrId, Solved)>>,
    data: HashMap<Key, Data>,
    /// Definitions of the reported units taken as axioms, with why.
    axioms: HashMap<Key, String>,
    /// The type of each definition whose body is being elaborated.
    pending: HashMap<Key, Raw>,
    /// Each definition's level parameters. See Note [Levels from the checker].
    level_params: HashMap<Key, Vec<(Name, Span)>>,
    /// The level of each `@Type` a signature writes, as the checker solved
    /// it.
    universes: HashMap<Aol<Expr>, RawLevel>,
    /// The definitions that are constants at their types, their bodies
    /// checked beside them: whether the body went through.
    /// See Note [Recursion assumed to terminate].
    assumed: HashMap<Key, bool>,
    rejected: HashMap<Key, Diagnostic>,
    /// The definitions being elaborated, outermost first.
    stack: Vec<Key>,
    /// For a type on `stack`, the lowest position on it of a type it
    /// reaches through the types it uses, when that is below its own.
    /// See Note [Types that recurse through each other].
    low: HashMap<Key, usize>,
    /// Types prepared to be declared with a type below them on `stack`, in
    /// the order they were finished.
    parts: Vec<Prepared>,
    /// Each type in `parts`, and the position on `stack` of the type it
    /// recurses through.
    waiting: HashMap<Key, usize>,
    /// How many fresh names the elaboration has made.
    fresh: u32,
    /// Each definition whose signature writes an effect without its
    /// arguments: the checker's type for it, in its unit, and the binder for
    /// each argument the checker generalised.
    /// See Note [Effect arguments left to inference].
    hidden: HashMap<Key, Hidden>,
    /// Whether a checker variable nothing fixes is closed rather than
    /// refused. See Note [Types nothing fixes].
    closing: bool,
    /// The expression a field is being read off, when it is one.
    projected: Option<Aol<Expr>>,
    /// The definitions with a recursive `let` lifted to a constant, whose
    /// recursion is assumed to terminate. See Note [Recursive lets lifted].
    lifted: std::collections::HashSet<Key>,
    /// The effectful lambda bodies being elaborated, innermost last, each
    /// with the rows it binds once. See Note [Rows bound once].
    row_frames: Vec<RowFrame>,
}

/// An effectful lambda body and the rows bound by a `let` ahead of it: the
/// kernel names in scope there, and each row with its name and term.
/// See Note [Rows bound once].
struct RowFrame {
    known: Vec<Name>,
    rows: Vec<(Raw, Name)>,
}

/// The checker's type for a definition, `ty` in unit `unit`, and the kernel
/// binder for each variable it generalises that the signature does not name.
#[derive(Clone)]
struct Hidden {
    unit: usize,
    ty: Type,
    /// Each binder, the variable it stands for, and whether it is a row.
    vars: Vec<(StrId, VarId, bool)>,
}

/// Where a term is elaborated: the unit whose names it uses, the local
/// variables in scope, and the definition it belongs to, which only it may
/// mention while it is being elaborated.
#[derive(Clone)]
struct Scope {
    unit: usize,
    /// The local variables, innermost last: each source name with the
    /// kernel's name for it. See Note [One namespace].
    locals: Vec<(StrId, Name)>,
    owner: Key,
    /// The names the owner's signature gives the checker's type variables.
    vars: std::rc::Rc<HashMap<VarId, String>>,
    /// The kernel's level parameter for each of the owner's level variables.
    levels: std::rc::Rc<HashMap<VarId, Name>>,
    /// Inside an arm of a match on an indexed family, where the checker's
    /// types read the indices refined and the kernel's variables do not.
    /// See Note [The checker's types in refining arms].
    refined: bool,
    /// The locals that are effect labels, `l: @Effect`.
    labels: Vec<StrId>,
    /// The effects the code being elaborated may perform, when it may
    /// perform any: it is then a computation in that row. See Note
    /// [Effectful code as computations].
    row: Option<std::rc::Rc<RowShape>>,
    /// The `let`-bound locals whose values the frontend evaluates in a
    /// type, each by its position in `locals`, with the value: inside a
    /// type, `n` after `let n = 3` is the `@Nat` 3, and `b` after
    /// `let b = n < 4` is the prelude's `3 < 4` (Frontend-Let-Transparent).
    statics: Vec<(usize, Raw)>,
    /// The kernel type of each local whose type the elaboration states, by
    /// its kernel name. See Note [Recursive lets lifted].
    types: Vec<(Name, std::rc::Rc<Raw>)>,
}

// Note [One namespace]
//
// A pattern may bind a name a type variable of the signature has, as in
// `&{ t: @Type } -> List t -> ...` matching `List.Cons.{ h, t }`: the
// frontend keeps reading `t` in the checker's types as the type. The
// kernel has one namespace, so a local that shadows another is bound under
// a fresh name, `t'2`, and the checker's types, which name the signature's
// variables, still reach the signature's `t`.

// Note [C-layout structs]
//
// A struct declared `@struct @extern "C"` is laid out as C lays it out, so
// it crosses an `@extern` call by value. The layout is the runtime's
// business: the frontend types its literals, fields and patterns as any
// other struct's, and so does the kernel, as a one-constructor inductive.
// A C union, `@union @extern "C"`, is not: its members share their storage,
// so a literal gives one member and a read of another reinterprets the
// bytes, which no inductive states. It stays named.

impl Scope {
    fn is_local(&self, name: StrId) -> bool {
        self.locals.iter().any(|(n, _)| *n == name)
    }

    /// The kernel's name for local `name`.
    fn local(&self, name: StrId) -> Option<&Name> {
        self.locals.iter().rev().find(|(n, _)| *n == name).map(|(_, k)| k)
    }

    /// Bind `name` as it is: a binder of a type, which the checker's types
    /// may name.
    fn push(&mut self, name: StrId) {
        if name.as_str() != "_" {
            self.locals.push((name, name.as_str().into()));
        }
    }

    /// Bind a local of a body, under a fresh name when it shadows another,
    /// and return the kernel's name for it.
    fn bind(&mut self, name: StrId) -> Name {
        let kernel: Name = match self.is_local(name) {
            true => format!("{name}'{}", self.locals.len()).into(),
            false => name.as_str().into(),
        };
        self.locals.push((name, kernel.clone()));
        kernel
    }

    /// The value local `name` holds in a type, when a `let` bound it to a
    /// size or a comparison of sizes.
    fn let_static(&self, name: StrId) -> Option<&Raw> {
        let at = self.locals.iter().rposition(|(n, _)| *n == name)?;
        self.statics.iter().find(|(i, _)| *i == at).map(|(_, r)| r)
    }

    /// Record that local `name` has kernel type `ty`.
    fn typed(&mut self, name: &Name, ty: &Raw) {
        self.types.push((name.clone(), std::rc::Rc::new(ty.clone())));
    }

    /// The kernel type recorded for local `name`.
    fn type_of_local(&self, name: &str) -> Option<&Raw> {
        self.types.iter().rev().find(|(n, _)| &**n == name).map(|(_, t)| &**t)
    }

    fn with(&self, names: impl IntoIterator<Item = StrId>) -> Scope {
        let mut s = self.clone();
        for n in names {
            s.push(n);
        }
        s
    }
}

fn raw(kind: RawKind, span: Span) -> Raw {
    Raw { kind, span }
}

fn var(name: &str, span: Span) -> Raw {
    raw(RawKind::Var(name.into(), Vec::new()), span)
}

fn app(f: Raw, a: Raw) -> Raw {
    let span = Span::new(f.span.start.min(a.span.start), f.span.end.max(a.span.end));
    raw(RawKind::App(Box::new(f), Box::new(a)), span)
}

fn hole(span: Span) -> Raw {
    raw(RawKind::Hole, span)
}

/// The level variables of a checker's level, in order, each once.
fn level_vars(types: &frontend::typing::types::Types, l: Type, out: &mut Vec<VarId>) {
    match types.node(l) {
        TypeNode::Var(v) if !out.contains(&v) => out.push(v),
        TypeNode::LevelAdd(x, _) => level_vars(types, x, out),
        TypeNode::LevelMax(a, b) => {
            level_vars(types, a, out);
            level_vars(types, b, out);
        }
        _ => {}
    }
}

/// `name + 1`: a frontend level, which is 1 or more, over the kernel's level
/// parameter `name`, which is 0 or more.
/// See Note [Declared types at every level].
fn level_above(name: &str, span: Span) -> RawLevel {
    RawLevel::Plus(Box::new(RawLevel::Name(name.into(), span)), 1)
}

fn sort(level: u32, span: Span) -> Raw {
    raw(RawKind::Sort(RawLevel::Num(level)), span)
}

// Note [Levels from the checker]
//
// The frontend's levels start at 1, the kernel's at 0, where its
// propositions live. A frontend level variable `v` is the kernel's `v + 1`
// over a level parameter `v`, so a level is never 0 where the frontend's
// never is: `@Type` in `ident : &{t: @Type} -> t -> t` is `@Type (u.0 + 1)`,
// and `imax` agrees with the frontend's `max`, as it does on nonzero
// levels. A constant level `n` is `n`.
//
// A definition's level parameters are the level variables of its type as
// the checker generalised it, named as the signature names them (`u: @l`)
// or `u.i`. The level of each `@Type` its signature writes is read by
// walking the written signature beside that type, the level of a
// `&{t: @Type}` field or a `(t: @Type) ->` binder being the variable `t`'s.
// The constraints between a definition's levels, inferred or stated with
// `if`, are not stated by level parameters, so such a definition is named
// rather than checked.
//
// A use leaves its levels out, and the kernel's spine infers them from the
// arguments' types, a `_`'s solution included. A level nothing fixes, as in
// `is_empty (new {})`, takes its least value, as the frontend settles a
// level its type does not mention (`Items::settling_free_levels`). A
// definition used in its own body is at its own levels.

// Note [Declared types at every level]
//
// A declared type's universe is the checker's closed form, `max(c,
// level(a) + k, ..)` over its parameters: each parameter at a bare `@Type` (or the first at a named
// level) is a level parameter `u.a` of the type, so `Box : (a: @Type) ->
// @Type` is `Box : (a: @Type (u.a + 1)) -> @Type (u.a + 1)` and `Box (@Type
// 1)` is `Box` at level 1. Every part of the closed form is 1 or more, so the
// universe is written as a successor, `@Type (@max u.a u.b + 1)`, which the
// spine matches against a type's universe. An index at a bare `@Type` is at
// level 1, as in the frontend. A parameter whose level the stated universe
// bounds has no level parameter that states the bound, and is named.
//
// The machine types over types, `@Vec a` and the rest, `@Comp r a` and
// `@Eff r a`, the monad over them, `@Slot l t` of a record, an effect's
// parameters, an operation's own type fields and a handler's result types
// are level-polymorphic the same way. A record type is the pairs `@Rec`
// computes to, built directly, so its fields may be at different levels;
// only the fields a row variable stands for are at level 1.
// See Note [Declaration levels].

// Note [Type-level functions unfolded]
//
// The frontend unfolds a type-level function at each use, glued to its
// name, so `Future : @Type -> @Type = \b => @Future b` takes a type at any
// level and `Future s` is at the level of `s`. Its
// result's level depends on its body, which a level parameter cannot say
// without the body, so a saturated use of one whose parameter is a bare
// `@Type` is unfolded here too: its body, its parameters bound to the
// arguments as `let`-transparent values are. The definition itself stays,
// at level 1, for a use that does not apply it to every argument.
// See Note [Glued aliases].

// Note [Recursion assumed to terminate]
//
// The frontend has general recursion; the kernel's definitions recurse only
// structurally (#546 makes termination an effect). Until then a recursive
// definition the kernel does not see as structural is checked as Lean
// checks a `partial def`: `f` is a constant at its type, and its body is
// checked against that type as a separate definition `f#body`, with `f` in
// scope as the constant. So the body is type-checked in full and only its
// termination is assumed; the constant never unfolds, so no conversion
// depends on that assumption, and what uses `f` is checked as before.
//
// Definitions that recurse through each other are found while elaborating:
// a use of a definition whose body is still being elaborated (its type is
// known, it is in `pending`) makes it a constant there and then, so the
// definition that uses it is an ordinary one. When its own body is done, it
// goes in as `f#body`. Of `is_even` and `is_odd`, whichever is elaborated
// first is the constant.
//
// A definition is first given to the kernel as itself, which takes a call
// on a field of a matched value as structural. One that calls itself
// outside every match cannot be structural, so it goes in as the constant
// and its body straight away, rather than after the kernel has checked its
// body up to that call.
//
// The assumption is the one an axiom at the type makes, which is what such a
// definition was before. A constant at an empty type would prove anything;
// the frontend allows `loop : Void = loop`, and #546 is what rules it out.

// Note [Units re-checked before]
//
// `ares build` and `ares run` re-check every unit of the program, and keep
// a unit's verdict in the build's cache, keyed by its source, the sources
// of every unit it can reach and the compiler. A unit whose verdict is
// cached is trusted: its definitions are not elaborated for their own
// sake, and a definition of it that another unit uses goes to the kernel
// as an axiom at its type, its body not elaborated or checked. That is
// what makes a build that changed one module pay for that module only.
//
// An axiom at the type of a definition that has a body takes definitional
// equalities away and adds none, so what checks against it checks against
// the definition too, and a verdict reached with trusted units holds of
// the whole program. A definition that returns a type keeps its body, since
// conversion unfolds such definitions wherever their uses appear in types,
// and so does each of CORE's `@Nat` instances, which the kernel prelude's
// operations stand for. A use that needed another definition to unfold
// fails to check; the driver then re-checks the whole program with nothing
// trusted, and only a rejection found that way is reported.

// Note [Recursive lets lifted]
//
// A recursive local `let f : T = v`, which `v` mentions, is lifted out and
// taken as a recursive global is: a constant `owner#let.f%n : (x1: T1) ->
// .. -> (xk: Tk) -> T` over the locals `v` and `T` capture, closed under the
// locals their types mention and in the order they were bound, and beside it
// the definition `owner#let.f%n#body = \x1 .. xk => let f : T =
// owner#let.f%n x1 .. xk in v`, which the kernel checks. The `let` is then
// `let f : T = owner#let.f%n x1 .. xk`. A captured local needs a type the
// elaboration states: a lambda parameter's, a `let`'s or a `&` field's,
// which `Scope::types` keeps. One without, such as a pattern's binder, leaves
// the definition named. The owner's level parameters are the constant's too,
// and the owner is reported as checked assuming its recursion terminates.
// See Note [Recursion assumed to terminate].

// Note [Types nothing fixes]
//
// The checker may leave a variable unsolved where nothing fixes it: the
// element type of `[]` in `is_empty []`, the result of an operation whose
// continuation is dropped (`Exn.throw "x"; 100`), a slice size nothing reads.
// The frontend's judgement holds at any instance of such a variable, so the
// kernel may be given any closed type there. A definition the kernel refuses
// for an argument it cannot infer, or whose elaboration meets a type the
// checker left open, is elaborated again with each such variable closed: a
// size is `0`, a type at level `n + 1` is `@Type n`, and any other type is
// `@Unit`. The second elaboration is taken only when the kernel checks it,
// because the checker's recorded types are not always zonked through every
// path (a constructor in a struct update can keep a copy of a variable the
// field's type solved, and a dependent field's size can be one the checker
// does not relate to the pattern's binder), and closing such a variable
// gives an ill-typed term.

// Note [Operators solved by their result]
//
// The checker records at a binary or unary operator the type of its
// application, not of the operator. So the `&` fields of `(++) : &{t: @Type,
// d: ICat t} -> t -> t -> t` at `k true ++ k false` are read off by walking
// the signature past its operands, `t` beside the application's type, and the
// use is not ascribed that type. A field only an operand fixes is a `_`, as
// before, and the kernel infers it from the operand.

// Note [Fields only an instance fixes]
//
// A `&` type field that only an instance field's class mentions, as `e` in
// `when : &{c t e: @Type, r: @Row, d: IToResult c t e} -> c -> (t -> <r> {})
// -> <r> {}`, is not in the use's type, so walking the signature beside it
// cannot find it, and the kernel infers no field under the instance it is
// passed with. The checker keeps, for each use, the type
// it required of the use's instance fields (`Checker::ctx_req`), `IToResult
// (Opt @Int) @Int {}` there, a tuple for several, and each instance field's
// written class is walked beside it.
// See Note [Solutions read off the use's type].

// Note [Names qualified by a module]
//
// The frontend's types are named globally: `O.Opt` under
// `$ @import O = ARESxOPT` is CORE's `Opt`, which `ARESxOPT` uses but does
// not declare. So a qualified type `M.T` is the declaration of `T` that
// module `M` sees, its own or one it imports, looked up in the units of `M`
// (a module in parts has one per part). `M.T.{ .. }` with `M` a module or an
// alias is a literal of the struct `T` (#449), and so is the pattern
// written that way, not a constructor `T` of a union `M`.

// Note [Fields after explicit parameters]
//
// A `&` may stand after explicit parameters, `clamp_below : &{t: @Type, o:
// IOrder t} -> t -> &{lo: IZero t} -> t -> t`, so that an explicit
// `&{ .lo = ten }` at a use goes where its parameter stands. That is
// syntax only: the checker resolves every field at the use, and the
// desugarer passes them all ahead of the explicit arguments. So the
// kernel's type binds every field first, `(t: @Type 1) -> (o: IOrder t) ->
// (lo: IZero t) -> t -> t -> t`, as it binds a leading `&`. A field whose
// type names an explicit parameter before it cannot move ahead of it, and
// stays named.

// Note [Compiler-provided terms as postulates]
//
// Some terms no module defines: the compiler provides them. An allocation
// `@Array.{ n }` is `@array_alloc n`, as the desugarer writes it, and a
// constant of the built-in `TARGET` namespace (`TARGET.int_bits`,
// `TARGET.os`) is whatever the target says. Each is a postulate, as an
// extern is an axiom: `@array_alloc : @Int -> @Array`, and `TARGET.x` at
// the type the checker gave it. The kernel checks what uses them, and
// `ares check --axioms` lists them among what a definition holds with.

// Note [Sizes the normaliser equates]
//
// The frontend compares sizes by normalising them to polynomials (Z/2^64), so
// `n + n` is `2 * n` and `m + n` is `n + m`. The kernel's conversion is
// computation: `+` recurses on its right side, so `n + 0` is `n` but `0 + n`
// is not, and the ring laws hold only as theorems, proved by induction. A
// definition whose type does arithmetic on size variables, and which the
// kernel finds ill-typed, is put down to that difference and named, until
// the elaboration passes the proofs (#549); it is not reported as a bug.

/// Whether a definition of type `ty` returns a type: `ty` is a universe
/// under its binders.
fn returns_type(ty: &Raw) -> bool {
    match &ty.kind {
        RawKind::Pi(_, _, cod) => returns_type(cod),
        RawKind::Sort(_) => true,
        _ => false,
    }
}

/// Whether `r` uses `name` outside the arms of every match in it, where the
/// kernel never takes a call as structural.
/// See Note [Recursion assumed to terminate].
fn mentions_outside_matches(r: &Raw, name: &str) -> bool {
    match &r.kind {
        RawKind::Var(n, _) => &**n == name,
        RawKind::Match(s, _) => mentions_outside_matches(s, name),
        _ => {
            let mut found = false;
            each_raw_child(r, &mut |c| found = found || mentions_outside_matches(c, name));
            found
        }
    }
}

/// Whether a type does arithmetic on something other than numerals.
fn has_size_arithmetic(ty: &Raw) -> bool {
    let mut found = false;
    walk_raw(ty, &mut |r| {
        if let RawKind::Operator(_, args) = &r.kind {
            found |= args.iter().any(|a| !matches!(a.kind, RawKind::Nat(_)));
        }
    });
    found
}

/// Whether a type is a universe or a function into one: the type of a
/// type-level definition.
fn ends_in_sort(ty: &Raw) -> bool {
    match &ty.kind {
        RawKind::Sort(_) => true,
        RawKind::Pi(_, _, cod) => ends_in_sort(cod),
        _ => false,
    }
}

impl<'c, 'a, 's> Elab<'c, 'a, 's> {
    fn new(comp: &'c Compilation<'c, 'a>, src: &'s str, reported: Vec<bool>, trusted: Vec<bool>) -> Self {
        let mut index = HashMap::new();
        for (u, unit) in comp.units.iter().enumerate() {
            let module = unit.checker.module_name();
            let items = comp.ast.slice(unit.program.items);
            let spans = comp.ast.slice(unit.program.spans);
            for (item, at) in items.iter().zip(spans) {
                if let Some(name) = item_name(item) {
                    index.entry((module, name)).or_insert((u, item, at.name.unwrap_or(at.full)));
                }
            }
        }
        Elab {
            comp,
            reported,
            trusted,
            items: Items::new(src).settling_free_levels().without_suggestions(),
            homes: comp.units.iter().map(|u| u.checker.homes()).collect(),
            index,
            state: HashMap::new(),
            profiles: HashMap::new(),
            data: HashMap::new(),
            axioms: HashMap::new(),
            pending: HashMap::new(),
            level_params: HashMap::new(),
            universes: HashMap::new(),
            assumed: HashMap::new(),
            rejected: HashMap::new(),
            stack: Vec::new(),
            low: HashMap::new(),
            parts: Vec::new(),
            waiting: HashMap::new(),
            fresh: 0,
            hidden: HashMap::new(),
            closing: false,
            projected: None,
            lifted: Default::default(),
            row_frames: Vec::new(),
        }
    }

    fn ast(&self) -> &'a Ast {
        self.comp.ast
    }

    /// Elaborate the definitions of unit `u`, recording in `report` what the
    /// kernel made of each, and return the ones it holds as globals.
    fn unit(&mut self, u: usize, report: &mut Report) -> Vec<(Key, String, Name)> {
        let module = self.comp.units[u].checker.module_name();
        let mut held = Vec::new();
        for item in self.ast().slice(self.comp.units[u].program.items) {
            let Some(name) = item_name(item) else { continue };
            let key = (module, name);
            let shown = name.to_string();
            match self.require(key) {
                Ok(global) => {
                    if !self.rejected.contains_key(&key) {
                        held.push((key, shown.clone(), global));
                    }
                    if let Some(reason) = self.axioms.get(&key) {
                        report.opaque.push((shown, reason.clone()));
                    } else if self.assumed.get(&key) == Some(&true) || self.lifted.contains(&key) {
                        report.assumed.push(shown);
                    } else if !self.rejected.contains_key(&key) {
                        report.checked.push(shown);
                    }
                }
                Err(reason) if !self.rejected.contains_key(&key) => report.opaque.push((shown, reason)),
                Err(_) => {}
            }
        }
        held
    }

    fn expr_span(&self, e: Aol<Expr>) -> Span {
        self.ast().expr_span(e).unwrap_or(Span::at(0))
    }

    /// Add `item` to the kernel's signature.
    fn emit(&mut self, item: Item) -> Result<(), Diagnostic> {
        self.items.check(&item)
    }

    // ## Definitions

    /// The kernel's name for definition `key`, elaborating it (and what it
    /// uses) first.
    fn require(&mut self, key: Key) -> Out<Name> {
        if key.0.as_str() == CORE {
            if let Some((_, k)) = PRELUDE_NAMES.iter().find(|(n, _)| *n == key.1.as_str()) {
                self.ensure_bool();
                return Ok((*k).into());
            }
        }
        // See Note [Types that recurse through each other].
        let reached = match (self.waiting.get(&key), self.state.get(&key)) {
            (Some(&p), _) => Some(p),
            (None, Some(State::Busy)) if self.is_type(key) => self.stack.iter().position(|k| *k == key),
            _ => None,
        };
        if let Some(p) = reached {
            if self.stack[p..].iter().all(|k| self.is_type(*k)) {
                let top = *self.stack.last().expect("a use is inside a definition");
                let low = self.low.entry(top).or_insert(p);
                *low = (*low).min(p);
                return Ok(Self::kernel_name(key));
            }
        }
        match self.state.get(&key) {
            Some(State::Ready(name)) => return Ok(name.clone()),
            Some(State::Failed(why)) => return Err(why.clone()),
            // A definition whose body uses this one.
            // See Note [Recursion assumed to terminate].
            Some(State::Busy) if self.assumed.contains_key(&key) => return Ok(Self::kernel_name(key)),
            Some(State::Busy) if self.pending.contains_key(&key) => {
                let name = Self::kernel_name(key);
                let span = self.index[&key].2;
                let ty = self.pending[&key].clone();
                let level_params = self.level_params.get(&key).cloned().unwrap_or_default();
                let constant = Item { name: name.clone(), span, level_params, ty, body: ItemBody::Axiom };
                self.emit(constant).map_err(|d| self.type_rejected(key, d))?;
                self.assumed.insert(key, false);
                return Ok(name);
            }
            Some(State::Busy) => {
                return Err(format!("recursion through `{}` with another definition, which the kernel cannot see as structural (#546)", key.1))
            }
            None => {}
        }
        let Some(&(unit, item, span)) = self.index.get(&key) else {
            return Err(format!("`{}.{}` is a compiler builtin", key.0, key.1));
        };
        self.state.insert(key, State::Busy);
        self.stack.push(key);
        let closing = std::mem::replace(&mut self.closing, false);
        let row_frames = std::mem::take(&mut self.row_frames);
        let done = self.elaborate(key, unit, item, span);
        self.row_frames = row_frames;
        self.closing = closing;
        self.stack.pop();
        self.low.remove(&key);
        match &done {
            Ok(name) => self.state.insert(key, State::Ready(name.clone())),
            Err(why) => self.state.insert(key, State::Failed(why.clone())),
        };
        done
    }

    /// Whether `key` declares a type: a struct or a union.
    fn is_type(&self, key: Key) -> bool {
        matches!(self.index.get(&key), Some((_, AstItem::Struct { .. } | AstItem::Union { .. }, _)))
    }

    fn kernel_name(key: Key) -> Name {
        format!("{}.{}", key.0, key.1).into()
    }

    fn elaborate(&mut self, key: Key, unit: usize, item: &'a AstItem, span: Span) -> Out<Name> {
        let name = Self::kernel_name(key);
        let vars = std::rc::Rc::new(self.comp.units[unit].checker.sig_names(key.1));
        let mut scope = Scope { unit, locals: Vec::new(), owner: key, vars, levels: Default::default(), refined: false, labels: Vec::new(), row: None, statics: Vec::new(), types: Vec::new() };
        let hidden = match item {
            AstItem::Def { sig: Some(sig), .. } => self.hidden_args(key, *sig, &scope)?,
            _ => None,
        };
        if let Some(h) = &hidden {
            let mut vars = (*scope.vars).clone();
            vars.extend(h.vars.iter().map(|(n, v, _)| (*v, n.to_string())));
            scope.vars = std::rc::Rc::new(vars);
            self.hidden.insert(key, h.clone());
        }
        if let AstItem::Def { sig: Some(sig), .. } | AstItem::Alias { sig, .. } = item {
            scope.levels = std::rc::Rc::new(self.def_levels(key, *sig, &scope)?);
        }
        let level_params = self.level_params.get(&key).cloned().unwrap_or_default();
        match item {
            AstItem::Def { sig: None, .. } => Err("no type is written for it".into()),
            AstItem::Def { sig: Some(sig), body, .. } | AstItem::Alias { sig, body, .. } => {
                let (ty, ctx_names, profile, labels) = self.signature(*sig, hidden.as_ref(), &scope)?;
                self.profiles.insert(key, ctx_names.iter().copied().zip(profile).collect());
                // See Note [Units re-checked before].
                if self.trusted[unit] && matches!(item, AstItem::Def { .. }) && !returns_type(&ty) && !Self::is_nat_instance(key) {
                    let item = Item { name: name.clone(), span, level_params, ty, body: ItemBody::Axiom };
                    self.emit(item).map_err(|d| self.type_rejected(key, d))?;
                    return Ok(name);
                }
                if matches!(item, AstItem::Def { .. }) {
                    self.pending.insert(key, ty.clone());
                }
                let own = self.reported[unit];
                let mut inner = scope.with(ctx_names.iter().copied());
                inner.labels = labels;
                let mut cur = &ty;
                for n in &ctx_names {
                    let RawKind::Pi(_, dom, cod) = &cur.kind else { break };
                    inner.typed(&n.as_str().into(), dom);
                    cur = cod;
                }
                let mut checked = match self.def_body(key, item, *body, &ctx_names, &inner, span) {
                    Ok(b) => Ok(self.define(key, &name, b, &ty, &level_params, span)),
                    Err(why) => Err(why),
                };
                // See Note [Types nothing fixes].
                let open = match &checked {
                    Ok(Err(d)) => Self::cannot_infer(d),
                    Err(why) => why == LEFT_OPEN,
                    Ok(Ok(())) => false,
                };
                if open && !self.closing {
                    self.closing = true;
                    let closed = self.def_body(key, item, *body, &ctx_names, &inner, span);
                    self.closing = false;
                    if let Ok(b) = closed {
                        if let Ok(()) = self.define(key, &name, b, &ty, &level_params, span) {
                            checked = Ok(Ok(()));
                        }
                    }
                }
                self.pending.remove(&key);
                let axiom = |ty: Raw| Item { name: name.clone(), span, level_params: level_params.clone(), ty, body: ItemBody::Axiom };
                let why = match checked {
                    Ok(Ok(())) => return Ok(name),
                    Ok(Err(d)) => {
                        if Self::is_recursion_error(&d, &name) {
                            "recursion the kernel does not see as structural (#546)".to_string()
                        } else if Self::is_kernel_limit(&d) {
                            format!("the kernel cannot yet: {}", d.root().msg)
                        } else if d.root().code == Code::TypeMismatch && has_size_arithmetic(&ty) {
                            // See Note [Sizes the normaliser equates].
                            format!("{} (the frontend equates sizes by their normal form, #549)", d.root().msg)
                        } else if d.root().code == Code::TypeMismatch && effects::reordered(&d.root().msg) {
                            "effect rows the checker and the signature order differently, inside a type the elaboration does not convert".to_string()
                        } else if d.root().code == Code::TypeMismatch && records::bridged(&d.root().msg) {
                            // See Note [Records as nested pairs].
                            "a struct the frontend equates with a record away from an argument, where the elaboration converts it".to_string()
                        } else {
                            if own {
                                self.rejected.insert(key, d);
                            }
                            String::new()
                        }
                    }
                    Err(why) => why,
                };
                if !self.assumed.contains_key(&key) {
                    self.emit(axiom(ty)).map_err(|d| self.type_rejected(key, d))?;
                }
                if own && !self.rejected.contains_key(&key) {
                    self.axioms.insert(key, why);
                }
                Ok(name)
            }
            AstItem::Struct { sig, fields, splices, abi, c_union, .. } => {
                if !self.ast().slice(*splices).is_empty() {
                    return Err("a struct with `!` entries".into());
                }
                // See Note [C-layout structs].
                let _ = abi;
                if *c_union {
                    return Err("a C union, whose members share their storage".into());
                }
                let fields: Vec<(StrId, Aol<Expr>)> = self.ast().slice(*fields).iter().map(|f| (f.name, f.ty)).collect();
                let mark = self.parts.len();
                let prepared = self.structure(key, span, *sig, &fields, &scope);
                self.declare(key, prepared, mark)
            }
            AstItem::Union { sig, variants, splices, .. } => {
                if !self.ast().slice(*splices).is_empty() {
                    return Err("a union with `!` entries".into());
                }
                let mark = self.parts.len();
                let prepared = self.union(key, span, *sig, self.ast().slice(*variants), &scope);
                self.declare(key, prepared, mark)
            }
            AstItem::Effect { sig, .. } => self.effect(key, span, *sig, &scope),
            _ => unreachable!("only named items are indexed"),
        }
    }

    /// The body of definition `key`, `item`, under its `&` binders.
    fn def_body(&mut self, key: Key, item: &'a AstItem, body: Aol<Expr>, ctx_names: &[StrId], inner: &Scope, span: Span) -> Out<Raw> {
        let body_raw = match (item, self.ast().expr(body)) {
            _ if Self::is_nat_instance(key) => self.nat_instance(key, span),
            (_, Expr::Extern { .. } | Expr::Builtin) => Err("an extern".to_string()),
            // A type-level function's body is read as a type.
            (AstItem::Alias { params, ty: body_ty, .. }, _) => {
                let params = self.ast().slice(*params).to_vec();
                self.type_expr(*body_ty, &inner.with(params.iter().copied()))
                    .map(|b| params.iter().rev().fold(b, |b, p| raw(RawKind::Lam(p.as_str().into(), None, Box::new(b)), span)))
            }
            _ => self.expr(body, inner),
        };
        body_raw.map(|b| ctx_names.iter().rev().fold(b, |b, n| raw(RawKind::Lam(n.as_str().into(), None, Box::new(b)), span)))
    }

    /// Give definition `key`, named `name`, to the kernel with body `b`: as
    /// itself, or, when it recurses other than structurally or is already a
    /// constant, as the constant and `name#body` beside it.
    /// See Note [Recursion assumed to terminate].
    fn define(&mut self, key: Key, name: &Name, b: Raw, ty: &Raw, level_params: &[(Name, Span)], span: Span) -> Result<(), Diagnostic> {
        let body_item = |b: Raw| Item { name: format!("{name}#body").into(), span, level_params: level_params.to_vec(), ty: ty.clone(), body: ItemBody::Definition(b) };
        if self.assumed.contains_key(&key) {
            self.emit(body_item(b))?;
            self.assumed.insert(key, true);
            return Ok(());
        }
        let recursive = self.raw_mentions(&b, name);
        if !recursive || !mentions_outside_matches(&b, name) {
            let def = Item { name: name.clone(), span, level_params: level_params.to_vec(), ty: ty.clone(), body: ItemBody::Definition(b.clone()) };
            let d = match self.emit(def) {
                Ok(()) => return Ok(()),
                Err(d) => d,
            };
            if !recursive || !Self::is_recursion_error(&d, name) {
                return Err(d);
            }
        }
        let axiom = Item { name: name.clone(), span, level_params: level_params.to_vec(), ty: ty.clone(), body: ItemBody::Axiom };
        self.emit(axiom)?;
        self.assumed.insert(key, false);
        self.emit(body_item(b))?;
        self.assumed.insert(key, true);
        Ok(())
    }

    /// Whether the kernel refused a definition for an argument it could not
    /// infer.
    fn cannot_infer(d: &Diagnostic) -> bool {
        d.root().code == Code::TypeAnnotationRequired
    }

    /// Whether the kernel rejected definition `name` for calling itself other
    /// than structurally, which the frontend allows: it has general recursion.
    fn is_recursion_error(d: &Diagnostic, name: &str) -> bool {
        let msg = &d.root().msg;
        msg.starts_with(&format!("`{name}` calls itself")) || *msg == format!("unknown name `{name}`")
    }

    /// Whether the kernel refused a definition for want of something it does
    /// not do yet (inferring an argument, a match on an index that is not a
    /// variable), rather than finding it ill-typed.
    fn is_kernel_limit(d: &Diagnostic) -> bool {
        matches!(d.root().code, Code::Unsupported | Code::TypeAnnotationRequired)
    }

    /// Whether `key` is one of CORE's instances on `@Nat` that the kernel
    /// prelude's operations stand for.
    fn is_nat_instance(key: Key) -> bool {
        key.0.as_str() == CORE && NAT_INSTANCES.iter().any(|(n, _)| *n == key.1.as_str())
    }

    /// CORE's instance `key` on `@Nat`, built from the kernel prelude's
    /// operation, which computes: `IAdd.@mk (+)`.
    fn nat_instance(&mut self, key: Key, span: Span) -> Out<Raw> {
        let (_, op) = NAT_INSTANCES.iter().find(|(n, _)| *n == key.1.as_str()).expect("a mapped instance");
        let Some(&(_, AstItem::Def { sig: Some(sig), .. }, _)) = self.index.get(&key) else {
            return Err("an instance CORE no longer declares".into());
        };
        let Expr::App(class, _) = self.ast().expr(*sig) else { return Err("an instance of an unexpected type".into()) };
        let Some((_, class)) = self.ast().type_con(*class) else { return Err("an instance of an unexpected type".into()) };
        let data = self.require((key.0, class))?;
        Ok(raw(RawKind::Ctor { data: Some(data), tag: STRUCT_TAG.into(), fields: vec![(None, var(op, span))] }, span))
    }

    /// A rejected type: the kernel could not state `key` at all.
    fn type_rejected(&mut self, key: Key, d: Diagnostic) -> String {
        if Self::is_kernel_limit(&d) {
            return format!("the kernel cannot yet: {}", d.root().msg);
        }
        let why = format!("the kernel rejects its type: {}", d.root().msg.clone());
        if self.index.get(&key).is_some_and(|(u, ..)| self.reported[*u]) {
            self.rejected.insert(key, d);
        }
        why
    }

    /// `Bool` is the prelude's: record its constructors.
    fn ensure_bool(&mut self) {
        let key = (StrId::intern(CORE), StrId::intern("Bool"));
        self.data.entry(key).or_insert_with(|| Data {
            name: "Bool".into(),
            variants: vec![(StrId::intern("False"), 0, Vec::new()), (StrId::intern("True"), 0, Vec::new())],
            level: 1,
            indexed: false,
            params: Vec::new(),
            ctors: Vec::new(),
        });
    }

    // Rule [Effect-Postulates]
    /// `@Row`, with `@Label`, `@Eff` and `@Comp`, defined the first time
    /// they are needed. See Note [Effects as opaque computations].
    fn row_type(&mut self, span: Span) -> Out<Raw> {
        if self.items.defines(ROW) {
            return Ok(var(ROW, span));
        }
        let emit = |elab: &mut Self, item: Item| elab.emit(item).map_err(|d| d.root().msg.clone());
        let item = |name: &str, ty: Raw, body: ItemBody| Item { name: name.into(), span, level_params: Vec::new(), ty, body };
        let pi = |dom: Raw, cod: Raw| raw(RawKind::Pi("_".into(), Box::new(dom), Box::new(cod)), span);
        emit(self, item(LABEL, sort(1, span), ItemBody::Axiom))?;
        let ctors = vec![
            RawConstructor { name: "Empty".into(), span, fields: Vec::new(), result: None },
            RawConstructor { name: "Extend".into(), span, fields: vec![("l".into(), var(LABEL, span)), ("r".into(), var(ROW, span))], result: None },
        ];
        emit(self, item(ROW, sort(1, span), ItemBody::Data(ctors)))?;
        let u = || raw(RawKind::Sort(level_above("u", span)), span);
        let leveled = |name: &str, ty: Raw, body: ItemBody| Item { name: name.into(), span, level_params: vec![("u".into(), span)], ty, body };
        emit(self, leveled(EFF, pi(var(ROW, span), pi(u(), u())), ItemBody::Axiom))?;
        let arm = |tag: &str, fields: Vec<(Option<Name>, Name)>, body: Raw| RawArm {
            pattern: RawPattern::Ctor { data: Some(ROW.into()), tag: tag.into(), fields },
            body,
            span,
        };
        let arms = vec![
            arm("Empty", Vec::new(), var("b", span)),
            arm("Extend", vec![(None, "_".into()), (None, "_".into())], app(app(var(EFF, span), var("r", span)), var("b", span))),
        ];
        let matched = raw(RawKind::Match(Box::new(var("r", span)), arms), span);
        let body = raw(RawKind::Lam("r".into(), None, Box::new(raw(RawKind::Lam("b".into(), None, Box::new(matched)), span))), span);
        emit(self, leveled(COMP, pi(var(ROW, span), pi(u(), u())), ItemBody::Definition(body)))?;
        Ok(var(ROW, span))
    }

    /// `@Comp row b`, the computations that perform `row` and return `b`.
    fn computation(&mut self, row: Raw, b: Raw, span: Span) -> Out<Raw> {
        self.row_type(span)?;
        Ok(app(app(var(COMP, span), row), b))
    }

    /// The row of the labels `entries` (name and kernel term), in order,
    /// ahead of `tail`.
    fn row(&mut self, entries: Vec<(String, Raw)>, tail: Option<Name>, span: Span) -> Out<Raw> {
        self.shape_raw(&RowShape { entries, tail }, span)
    }

    /// Effect `name` as a label, its arguments still to apply.
    fn label(&mut self, name: StrId, scope: &Scope, span: Span) -> Out<(String, Raw)> {
        if scope.is_local(name) {
            let k = scope.local(name).expect("a local").clone();
            return Ok((k.to_string(), var(&k, span)));
        }
        if name.as_str().starts_with('@') && !self.index.contains_key(&(StrId::intern(CORE), name)) {
            self.row_type(span)?;
            let l = self.postulate(name.as_str(), var(LABEL, span), span)?;
            return Ok((name.to_string(), l));
        }
        let key = self.effect_key(name, scope).ok_or_else(|| format!("the effect `{name}`, which no module in scope declares"))?;
        let k = self.reference(key, scope)?;
        Ok((k.to_string(), var(&k, span)))
    }

    /// How many parameters effect `name` takes.
    fn effect_arity(&self, name: StrId, scope: &Scope) -> usize {
        let Some(key) = self.effect_key(name, scope) else { return 0 };
        let Some(&(_, AstItem::Effect { sig, .. }, _)) = self.index.get(&key) else { return 0 };
        let mut arity = 0;
        let mut cur = *sig;
        while let Expr::Arrow { to, .. } = self.ast().expr(cur) {
            arity += 1;
            cur = *to;
        }
        arity
    }

    /// A row as written, `<E a, F | e>`.
    fn written_row(&mut self, row: &frontend::EffectRow, scope: &Scope, span: Span) -> Out<Raw> {
        let mut entries = Vec::new();
        for entry in self.ast().slice(row.entries).to_vec() {
            if entry.meta.is_some() {
                return Err("a row with a splice".into());
            }
            let (key, mut l) = self.label(entry.name, scope, span)?;
            if self.ast().slice(entry.args).len() < self.effect_arity(entry.name, scope) {
                return Err(format!("`{}` written without its arguments, which the checker matches against any", entry.name));
            }
            for a in self.ast().slice(entry.args).to_vec() {
                l = app(l, self.type_expr(a, scope)?);
            }
            entries.push((key, l));
        }
        let tail = match row.tail {
            // `<l>` with `l: @Effect` is one label, not a tail.
            Some(t) if scope.labels.contains(&t) => {
                let k = scope.local(t).expect("a local").clone();
                entries.push((k.to_string(), var(&k, span)));
                None
            }
            Some(t) if scope.is_local(t) => Some(scope.local(t).expect("a local").clone()),
            Some(t) => return Err(format!("the row variable `{t}`, which nothing binds")),
            None => None,
        };
        self.row(entries, tail, span)
    }

    /// A row of the checker's.
    fn frontend_row(&mut self, t: Type, scope: &Scope) -> Out<Raw> {
        self.frontend_row_without(t, &[], scope)
    }

    /// A row of the checker's without one label of each name in `drop`: the
    /// tail of a written row that names those labels ahead of it.
    fn frontend_row_without(&mut self, t: Type, drop: &[StrId], scope: &Scope) -> Out<Raw> {
        let shape = self.frontend_shape(t, drop, scope)?;
        self.shape_raw(&shape, Span::at(0))
    }

    /// A row of the checker's as entries and tail, in the checker's order,
    /// without one label of each name in `drop`.
    fn frontend_shape(&mut self, mut t: Type, drop: &[StrId], scope: &Scope) -> Out<RowShape> {
        let mut drop = drop.to_vec();
        let mut entries = Vec::new();
        let tail = loop {
            let types = self.comp.units[scope.unit].checker.types();
            match types.node(t) {
                TypeNode::RowEmpty => break None,
                TypeNode::RowExtend(label, args, rest) => {
                    let name = match types.node(label) {
                        TypeNode::Con(n) => n,
                        TypeNode::Var(id) => StrId::intern(scope.vars.get(&id).ok_or("an effect the checker left open")?),
                        _ => return Err("a label of an unexpected shape".into()),
                    };
                    let args = match types.node(args) {
                        // A label variable stands for an effect with its arguments.
                        _ if matches!(types.node(label), TypeNode::Var(_)) || self.effect_arity(name, scope) == 0 => Vec::new(),
                        TypeNode::Tuple(items) => types.items(items),
                        TypeNode::RowEmpty => return Err("an effect whose arguments this module cannot see".into()),
                        _ => vec![args],
                    };
                    t = rest;
                    if let Some(i) = drop.iter().position(|d| *d == name) {
                        drop.remove(i);
                        continue;
                    }
                    let (key, mut l) = self.label(name, scope, Span::at(0))?;
                    for a in args {
                        l = app(l, self.frontend_type(a, scope)?);
                    }
                    entries.push((key, l));
                }
                TypeNode::Var(id) => match scope.vars.get(&id) {
                    Some(name) if scope.is_local(StrId::intern(name)) => break Some(scope.local(StrId::intern(name)).expect("a local").clone()),
                    _ => return Err("a row the checker left open".into()),
                },
                _ => return Err("a row of an unexpected shape".into()),
            }
        };
        Ok(RowShape { entries, tail })
    }

    /// An effect declaration, `$ E : (a: @Type) -> @Effect = ...`: a
    /// postulated label over its parameters. Its operations are not stated.
    fn effect(&mut self, key: Key, span: Span, sig: Aol<Expr>, scope: &Scope) -> Out<Name> {
        let name = Self::kernel_name(key);
        self.row_type(span)?;
        let mut cur = sig;
        let mut params = Vec::new();
        let mut inner = scope.clone();
        let (types, levels) = self.effect_param_levels(key, sig, "", span)?;
        let mut types = types.into_iter();
        while let Expr::Arrow { binder, from, effect: None, to } = self.ast().expr(cur) {
            let dom = match types.next().flatten() {
                Some(t) => t,
                None => self.type_expr(*from, &inner)?,
            };
            params.push((binder.map_or("_".into(), |b| Name::from(b.as_str())), dom));
            inner.locals.extend(binder.map(|b| (b, Name::from(b.as_str()))));
            cur = *to;
        }
        let ty = params.into_iter().rev().fold(var(LABEL, span), |cod, (n, dom)| raw(RawKind::Pi(n, Box::new(dom), Box::new(cod)), span));
        let level_params = levels.into_iter().map(|l| (l, span)).collect();
        let item = Item { name: name.clone(), span, level_params, ty, body: ItemBody::Axiom };
        self.emit(item).map_err(|d| self.type_rejected(key, d))?;
        let reach = self.effect_reach(key);
        self.items.set_label_reach(&name, reach);
        Ok(name)
    }

    /// The declared types of effect `key`'s module, by kernel name, that its
    /// operations reach through the module's declarations: a row that names
    /// the effect may hand any of them to a computation. A type of another
    /// module cannot reach back into this one, so the walk stays in it.
    /// See Note [Computations are strictly positive].
    fn effect_reach(&self, key: Key) -> Vec<Name> {
        let module = key.0;
        let mut seen: Vec<StrId> = vec![key.1];
        let mut reach = Vec::new();
        let mut todo: Vec<Aol<Expr>> = match self.index.get(&key) {
            Some((_, AstItem::Effect { ops, .. }, _)) => self.ast().slice(*ops).iter().map(|op| op.ty).collect(),
            _ => Vec::new(),
        };
        while let Some(t) = todo.pop() {
            let mut names = Vec::new();
            ty_names(self.ast(), t, &mut names);
            for n in names {
                if seen.contains(&n) {
                    continue;
                }
                seen.push(n);
                let Some((_, item, _)) = self.index.get(&(module, n)) else { continue };
                let ast = self.ast();
                match item {
                    AstItem::Struct { fields, .. } => {
                        reach.push(Self::kernel_name((module, n)));
                        todo.extend(ast.slice(*fields).iter().map(|f| f.ty));
                    }
                    AstItem::Union { variants, .. } => {
                        reach.push(Self::kernel_name((module, n)));
                        for v in ast.slice(*variants) {
                            match &v.payload {
                                Payload::None => {}
                                Payload::Bare(t) => todo.push(*t),
                                Payload::Fields(fs) => todo.extend(ast.slice(*fs).iter().map(|f| f.ty)),
                            }
                        }
                    }
                    AstItem::Effect { ops, .. } => todo.extend(ast.slice(*ops).iter().map(|op| op.ty)),
                    AstItem::Alias { ty, .. } => todo.push(*ty),
                    _ => {}
                }
            }
        }
        reach
    }

    /// `@Unit`, the type of `{}`, defined the first time it is needed.
    fn unit_type(&mut self, span: Span) -> Out<Raw> {
        if !self.items.defines(UNIT) {
            let ctor = RawConstructor { name: "unit".into(), span, fields: Vec::new(), result: None };
            let item = Item { name: UNIT.into(), span, level_params: Vec::new(), ty: sort(1, span), body: ItemBody::Data(vec![ctor]) };
            self.emit(item).map_err(|d| d.root().msg.clone())?;
        }
        Ok(var(UNIT, span))
    }

    fn unit_value(&mut self, span: Span) -> Out<Raw> {
        self.unit_type(span)?;
        Ok(var(UNIT_VALUE, span))
    }

    /// A postulated constant `name : ty`, declared the first time.
    fn postulate(&mut self, name: &str, ty: Raw, span: Span) -> Out<Raw> {
        if !self.items.defines(name) {
            let item = Item { name: name.into(), span, level_params: Vec::new(), ty, body: ItemBody::Axiom };
            self.emit(item).map_err(|d| d.root().msg.clone())?;
        }
        Ok(var(name, span))
    }

    /// `@array_alloc : @Int -> @Array`, the allocation `@Array.{ n }` makes.
    /// See Note [Compiler-provided terms as postulates].
    fn array_alloc(&mut self, span: Span) -> Out<Raw> {
        let array = self.machine_type("@Array", span)?;
        let ty = raw(RawKind::Pi("_".into(), Box::new(var("@Int", span)), Box::new(array)), span);
        self.postulate(ARRAY_ALLOC, ty, span)
    }

    /// A constant of the built-in `TARGET` namespace at `site`, a postulate
    /// at the type the checker gave it.
    /// See Note [Compiler-provided terms as postulates].
    fn target_constant(&mut self, site: Aol<Expr>, name: StrId, scope: &Scope, span: Span) -> Out<Raw> {
        let t = self.comp.units[scope.unit].checker.expr_ty(site).ok_or_else(|| format!("`{TARGET}.{name}`, which the checker did not type"))?;
        let ty = self.frontend_type(t, scope)?;
        self.postulate(&format!("{TARGET}.{name}"), ty, span)
    }

    /// The postulated machine type `name`, at its parameters' sorts.
    fn machine_type(&mut self, name: &str, span: Span) -> Out<Raw> {
        let Some((_, params)) = MACHINE_TYPES.iter().find(|(n, _)| *n == name) else {
            return Err(format!("the builtin type `{name}`"));
        };
        // A type over types is at their level, `@Vec a` at the level of `a`.
        // See Note [Declared types at every level].
        let generic = params.iter().any(|is_type| *is_type);
        let universe = || if generic { raw(RawKind::Sort(level_above("u", span)), span) } else { sort(1, span) };
        let ty = params.iter().rev().fold(universe(), |cod, is_type| {
            let dom = if *is_type { universe() } else { var("@Nat", span) };
            raw(RawKind::Pi("_".into(), Box::new(dom), Box::new(cod)), span)
        });
        if !generic {
            return self.postulate(name, ty, span);
        }
        if !self.items.defines(name) {
            let item = Item { name: name.into(), span, level_params: vec![("u".into(), span)], ty, body: ItemBody::Axiom };
            self.emit(item).map_err(|d| d.root().msg.clone())?;
        }
        Ok(var(name, span))
    }

    // ## Levels

    /// The level parameters of definition `key`, one for each level
    /// variable its type generalises, by the checker's variable; and the
    /// level of each `@Type` its signature writes, in `universes`.
    /// See Note [Levels from the checker].
    fn def_levels(&mut self, key: Key, sig: Aol<Expr>, scope: &Scope) -> Out<HashMap<VarId, Name>> {
        let checker = self.comp.units[scope.unit].checker;
        let Some(t) = checker.own_values().iter().find(|(n, _)| *n == key.1).map(|(_, t)| checker.zonk(*t)) else { return Ok(HashMap::new()) };
        let mut found: Vec<(Aol<Expr>, Type)> = Vec::new();
        let by_name: HashMap<&str, VarId> = scope.vars.iter().map(|(id, n)| (n.as_str(), *id)).collect();
        let fields: Vec<UseField> = self.ast().ctx_params.get(sig).map_or_else(Vec::new, |f| self.ast().slice(*f).to_vec());
        for f in &fields {
            if !self.is_universe(f.ty) {
                continue;
            }
            if let Some(l) = by_name.get(f.name.as_str()).and_then(|id| checker.var_level(*id)) {
                found.push((f.ty, l));
            }
        }
        self.walk_levels(sig, t, scope.unit, &mut found);
        let types = checker.types();
        let mut vars: Vec<VarId> = Vec::new();
        for (_, l) in &found {
            level_vars(types, *l, &mut vars);
        }
        // See Note [Effect arguments left to inference].
        for (_, v, is_row) in self.hidden.get(&key).map_or(&[][..], |h| &h.vars[..]) {
            if let (false, Some(l)) = (*is_row, checker.var_level(*v)) {
                level_vars(types, l, &mut vars);
            }
        }
        if vars.is_empty() {
            for (at, l) in found {
                if let TypeNode::Level(n) = types.node(l) {
                    self.universes.insert(at, RawLevel::Num(n));
                }
            }
            return Ok(HashMap::new());
        }
        let set: std::collections::HashSet<VarId> = vars.iter().copied().collect();
        if !checker.level_constraints_over(&set).is_empty() {
            return Err("constraints between its levels, which the kernel's level parameters do not state".into());
        }
        let span = self.index.get(&key).map_or(Span::at(0), |e| e.2);
        let mut names: HashMap<VarId, Name> = HashMap::new();
        let mut params = Vec::new();
        for (i, v) in vars.iter().enumerate() {
            let name: Name = match scope.vars.get(v) {
                Some(n) => n.as_str().into(),
                None => format!("u.{i}").into(),
            };
            params.push((name.clone(), span));
            names.insert(*v, name);
        }
        let inner = Scope { levels: std::rc::Rc::new(names.clone()), ..scope.clone() };
        for (at, l) in found {
            let level = self.frontend_level(l, &inner).ok_or("a level of an unexpected shape")?;
            self.universes.insert(at, level);
        }
        self.level_params.insert(key, params);
        Ok(names)
    }

    /// Whether a written type is a universe, `@Type` or `@Type l`.
    fn is_universe(&self, ty: Aol<Expr>) -> bool {
        match self.ast().expr(ty) {
            Expr::App(f, _) => self.ast().is_name(*f, "@Type"),
            _ => self.ast().is_name(ty, "@Type"),
        }
    }

    /// Each universe written in `written` with its level in `t`, the
    /// checker's type for it.
    fn walk_levels(&self, written: Aol<Expr>, t: Type, unit: usize, out: &mut Vec<(Aol<Expr>, Type)>) {
        let checker = self.comp.units[unit].checker;
        let types = checker.types();
        match (self.ast().expr(written), types.node(t)) {
            _ if self.is_universe(written) => {
                if let Some(l) = types.universe_level(t) {
                    out.push((written, l));
                }
                // A `(t: @Type) ->` binder's type is `@TypeOf t`, and its
                // level is `t`'s.
                if let TypeNode::App(head, arg) = types.node(t) {
                    if let (TypeNode::Con(c), TypeNode::Var(v)) = (types.node(head), types.node(arg)) {
                        if let (true, Some(l)) = (c.as_str() == frontend::typing::types::TYPE_OF, checker.var_level(v)) {
                            out.push((written, l));
                        }
                    }
                }
            }
            (Expr::Arrow { from, to, .. }, TypeNode::Arrow(a, b, _)) => {
                let (from, to) = (*from, *to);
                self.walk_levels(from, a, unit, out);
                self.walk_levels(to, b, unit, out);
            }
            (Expr::App(f, a), TypeNode::App(g, b)) if !self.ast().lambda_headed(written) => {
                let (f, a) = (*f, *a);
                self.walk_levels(f, g, unit, out);
                self.walk_levels(a, b, unit, out);
            }
            (Expr::Tuple(items), TypeNode::Tuple(ts)) => {
                let items = self.ast().slice(*items).to_vec();
                let ts = types.items(ts);
                if items.len() == ts.len() {
                    for (w, t) in items.into_iter().zip(ts) {
                        self.walk_levels(w, t, unit, out);
                    }
                }
            }
            _ => {}
        }
    }

    /// A level of the checker's, over the owner's level parameters: a
    /// level variable `v` is the kernel's `v + 1`. `None` for one the owner
    /// does not generalise. See Note [Levels from the checker].
    fn frontend_level(&self, l: Type, scope: &Scope) -> Option<RawLevel> {
        let types = self.comp.units[scope.unit].checker.types();
        Some(match types.node(l) {
            TypeNode::Level(n) => RawLevel::Num(n),
            TypeNode::Var(v) => level_above(scope.levels.get(&v)?, Span::at(0)),
            TypeNode::LevelAdd(x, n) => RawLevel::Plus(Box::new(self.frontend_level(x, scope)?), n),
            TypeNode::LevelMax(a, b) => RawLevel::Max(Box::new(self.frontend_level(a, scope)?), Box::new(self.frontend_level(b, scope)?)),
            _ => return None,
        })
    }

    // ## Signatures

    /// For a signature that writes an effect without its arguments, the
    /// checker's type for definition `key` and a binder for each of those
    /// arguments it generalised; `None` for one that writes them all.
    /// See Note [Effect arguments left to inference].
    fn hidden_args(&self, key: Key, sig: Aol<Expr>, scope: &Scope) -> Out<Option<Hidden>> {
        if !self.writes_bare_label(sig, scope) {
            return Ok(None);
        }
        let checker = self.comp.units[scope.unit].checker;
        let ty = checker.own_values().iter().find(|(n, _)| *n == key.1).map(|(_, t)| checker.zonk(*t));
        let ty = ty.ok_or("a signature the checker did not record")?;
        let mut found: Vec<(VarId, bool)> = Vec::new();
        self.label_arg_vars(ty, None, scope, &mut found);
        let vars = found
            .into_iter()
            .enumerate()
            .map(|(i, (v, is_row))| (StrId::intern(&format!("{}#{i}", if is_row { "r" } else { "t" })), v, is_row))
            .collect();
        Ok(Some(Hidden { unit: scope.unit, ty, vars }))
    }

    /// Whether written type `ty` has an effect in a row without the
    /// arguments it takes.
    fn writes_bare_label(&self, ty: Aol<Expr>, scope: &Scope) -> bool {
        match self.ast().expr(ty) {
            Expr::Arrow { from, effect, to, .. } => {
                let bare = effect.as_ref().is_some_and(|row| {
                    self.ast().slice(row.entries).iter().any(|e| e.meta.is_none() && self.ast().slice(e.args).len() < self.effect_arity(e.name, scope))
                });
                bare || self.writes_bare_label(*from, scope) || self.writes_bare_label(*to, scope)
            }
            Expr::App(a, b) => self.writes_bare_label(*a, scope) || self.writes_bare_label(*b, scope),
            Expr::Tuple(items) => self.ast().slice(*items).iter().any(|t| self.writes_bare_label(*t, scope)),
            Expr::RecordType { fields, .. } => self.ast().slice(*fields).iter().any(|f| self.writes_bare_label(f.ty, scope)),
            _ => false,
        }
    }

    /// Whether each parameter of effect `name` is a row.
    fn effect_param_rows(&self, name: StrId, scope: &Scope) -> Vec<bool> {
        let Some(key) = self.effect_key(name, scope) else { return Vec::new() };
        let Some(&(_, AstItem::Effect { sig, .. }, _)) = self.index.get(&key) else { return Vec::new() };
        let mut rows = Vec::new();
        let mut cur = *sig;
        while let Expr::Arrow { from, to, .. } = self.ast().expr(cur) {
            rows.push(self.ast().is_name(*from, ROW));
            cur = *to;
        }
        rows
    }

    /// The variables of the checker's type `t` in an effect's arguments that
    /// `scope` does not name, each once, with whether it is a row. `arg`
    /// says whether `t` is inside such arguments, and its sort there.
    fn label_arg_vars(&self, t: Type, arg: Option<bool>, scope: &Scope, out: &mut Vec<(VarId, bool)>) {
        let types = self.comp.units[scope.unit].checker.types();
        match types.node(t) {
            TypeNode::Var(v) => {
                if let Some(is_row) = arg {
                    if !scope.vars.contains_key(&v) && !out.iter().any(|(w, _)| *w == v) {
                        out.push((v, is_row));
                    }
                }
            }
            TypeNode::RowExtend(label, args, rest) => {
                let items = match types.node(args) {
                    TypeNode::Tuple(items) => types.items(items),
                    TypeNode::RowEmpty => Vec::new(),
                    _ => vec![args],
                };
                if let TypeNode::Con(name) = types.node(label) {
                    let rows = self.effect_param_rows(name, scope);
                    for (a, is_row) in items.into_iter().zip(rows) {
                        self.label_arg_vars(a, Some(is_row), scope, out);
                    }
                }
                self.label_arg_vars(rest, arg.map(|_| true), scope, out);
            }
            TypeNode::Arrow(a, b, eff) => {
                let inner = arg.map(|_| false);
                self.label_arg_vars(a, inner, scope, out);
                self.label_arg_vars(b, inner, scope, out);
                self.label_arg_vars(eff, arg.map(|_| true), scope, out);
            }
            TypeNode::App(f, a) => {
                self.label_arg_vars(f, None, scope, out);
                self.label_arg_vars(a, arg.map(|_| false), scope, out);
            }
            TypeNode::Tuple(items) => types.items(items).into_iter().for_each(|i| self.label_arg_vars(i, arg.map(|_| false), scope, out)),
            TypeNode::Record(row) => self.label_arg_vars(row, None, scope, out),
            TypeNode::RowField(_, ty, rest) => {
                self.label_arg_vars(ty, arg.map(|_| false), scope, out);
                self.label_arg_vars(rest, None, scope, out);
            }
            _ => {}
        }
    }

    /// A definition's type, its `&` fields first as explicit binders: the
    /// type, the fields' names, how a use solves each, and which are labels.
    /// The arguments `hidden` binds come after the `&` fields, and the type
    /// is then the checker's.
    fn signature(&mut self, sig: Aol<Expr>, hidden: Option<&Hidden>, scope: &Scope) -> Out<(Raw, Vec<StrId>, Vec<Solved>, Vec<StrId>)> {
        let fields: Vec<UseField> = self.ast().ctx_params.get(sig).map_or_else(Vec::new, |f| self.ast().slice(*f).to_vec());
        // See Note [Fields after explicit parameters].
        let mut explicit = Vec::new();
        let mut cur = sig;
        while let Expr::Arrow { binder, to, .. } = self.ast().expr(cur) {
            explicit.push(*binder);
            cur = *to;
        }
        for f in fields.iter().filter(|f| f.before != 0) {
            if explicit.iter().take(f.before as usize).flatten().any(|b| self.written_name(f.ty, *b)) {
                return Err("a `&` field whose type uses an explicit parameter before it".into());
            }
        }
        let mut inner = scope.clone();
        let mut binders = Vec::new();
        let mut profile = Vec::new();
        let record_rows = self.record_rows_of(sig);
        for f in &fields {
            // A sort may be written through a type-level global, `r: R`.
            let sort = self.comp.units[scope.unit].checker.field_sort(f.ty);
            let ty = match sort {
                Some("@Row") if record_rows.contains(&f.name) => self.fields_type(f.span)?,
                Some("@Row") => self.row_type(f.span)?,
                Some("@Effect") => {
                    self.row_type(f.span)?;
                    var(LABEL, f.span)
                }
                _ => self.type_expr(f.ty, &inner)?,
            };
            profile.push(match sort {
                Some(_) => Solved::Unified,
                None => self.solved(f.ty, &ty, &inner),
            });
            if sort == Some("@Effect") {
                inner.labels.push(f.name);
            }
            binders.push((f.name, ty, f.span));
            inner.push(f.name);
        }
        for (name, v, is_row) in hidden.map_or(&[][..], |h| &h.vars[..]) {
            let level = self.comp.units[scope.unit].checker.var_level(*v);
            let ty = match (*is_row, level) {
                (true, _) => self.row_type(Span::at(0))?,
                (false, None) => sort(1, Span::at(0)),
                (false, Some(l)) => raw(RawKind::Sort(self.frontend_level(l, scope).ok_or("an effect argument at a level of an unexpected shape")?), Span::at(0)),
            };
            profile.push(Solved::Unified);
            binders.push((*name, ty, Span::at(0)));
            inner.push(*name);
        }
        // A signature with a `_` (#535) has the type the checker filled in,
        // and so does one that leaves an effect's arguments to it.
        let body = match (self.written_hole(sig), hidden) {
            (_, Some(h)) => self.frontend_type(h.ty, &inner)?,
            (false, None) => self.type_expr(sig, &inner)?,
            (true, None) => {
                let checker = self.comp.units[scope.unit].checker;
                let filled = checker.own_values().iter().find(|(n, _)| *n == scope.owner.1).map(|(_, t)| *t);
                self.frontend_type(filled.ok_or("a signature with `_` the checker left unfilled")?, &inner)?
            }
        };
        let names = binders.iter().map(|(n, ..)| *n).collect();
        let ty = binders
            .into_iter()
            .rev()
            .fold(body, |cod, (n, dom, span)| raw(RawKind::Pi(n.as_str().into(), Box::new(dom), Box::new(cod)), span));
        Ok((ty, names, profile, inner.labels))
    }

    /// Whether a written type mentions the name `x`.
    fn written_name(&self, ty: Aol<Expr>, x: StrId) -> bool {
        if let Some((a, b)) = self.ast().size_operands(ty) {
            return self.written_name(a, x) || self.written_name(b, x);
        }
        match self.ast().expr(ty) {
            Expr::Var { module: None, name } => *name == x,
            Expr::App(a, b) => self.written_name(*a, x) || self.written_name(*b, x),
            Expr::Arrow { from, to, .. } => self.written_name(*from, x) || self.written_name(*to, x),
            Expr::Tuple(items) => self.ast().slice(*items).iter().any(|t| self.written_name(*t, x)),
            Expr::RecordType { fields, .. } => self.ast().slice(*fields).iter().any(|f| self.written_name(f.ty, x)),
            Expr::BinOp { lhs, rhs, .. } => self.written_name(*lhs, x) || self.written_name(*rhs, x),
            Expr::UnOp { operand, .. } => self.written_name(*operand, x),
            _ => false,
        }
    }

    /// Whether a written type has a `_` in it.
    fn written_hole(&self, ty: Aol<Expr>) -> bool {
        if let Some((a, b)) = self.ast().size_operands(ty) {
            return self.written_hole(a) || self.written_hole(b);
        }
        match self.ast().expr(ty) {
            Expr::Var { module: None, name } => name.as_str() == "_",
            Expr::App(a, b) if !self.ast().lambda_headed(ty) => self.written_hole(*a) || self.written_hole(*b),
            Expr::Arrow { from, to, .. } => self.written_hole(*from) || self.written_hole(*to),
            Expr::Tuple(items) => self.ast().slice(*items).iter().any(|t| self.written_hole(*t)),
            Expr::RecordType { fields, .. } => self.ast().slice(*fields).iter().any(|f| self.written_hole(f.ty)),
            _ => false,
        }
    }

    /// How a use solves a `&` field of type `ty` (written `written`).
    fn solved(&self, written: Aol<Expr>, ty: &Raw, scope: &Scope) -> Solved {
        if matches!(ty.kind, RawKind::Sort(_)) || matches!(&ty.kind, RawKind::Var(n, _) if matches!(&**n, "@Nat" | ROW | LABEL | records::FIELDS)) {
            return Solved::Unified;
        }
        if self.is_class(written, scope) {
            return Solved::Instance;
        }
        Solved::Proof
    }

    /// Whether a written type is an interface applied to its arguments.
    fn is_class(&self, ty: Aol<Expr>, scope: &Scope) -> bool {
        let Some((module, name)) = self.ast().type_con(self.ast().spine(ty).0) else { return false };
        let Some(key) = self.type_key(module, name, scope) else { return false };
        let Some(&(_, item, _)) = self.index.get(&key) else { return false };
        matches!(item, AstItem::Struct { sig, .. } if self.ast().classes.get(*sig).is_some())
    }

    /// Whether a name in term position names a type: a builtin one, or a
    /// declared struct or union.
    fn names_type(&self, module: Option<StrId>, name: StrId, scope: &Scope) -> bool {
        let text = name.as_str();
        if module.is_none() && text.starts_with('@') {
            let declared = matches!(self.index.get(&(StrId::intern(CORE), name)), Some((_, AstItem::Struct { .. } | AstItem::Union { .. }, _)));
            return declared
                || matches!(text, "@Type" | "@Class" | "@Nat" | "@Int" | "@Row" | "@Effect")
                || MACHINE_TYPES.iter().any(|(n, _)| *n == text);
        }
        let Some(key) = self.type_key(module, name, scope) else { return false };
        matches!(self.index.get(&key), Some((_, AstItem::Struct { .. } | AstItem::Union { .. } | AstItem::Effect { .. }, _)))
    }

    /// The declaration a type name names in `scope`.
    /// The effect `name` names in `scope`: effects have a namespace of their
    /// own in rows, apart from the types that may share their names.
    fn effect_key(&self, name: StrId, scope: &Scope) -> Option<Key> {
        let own = self.comp.units[scope.unit].checker.module_name();
        match self.index.get(&(own, name)) {
            Some((_, AstItem::Effect { .. }, _)) => Some((own, name)),
            _ => self.homes[scope.unit].effects.get(&name).map(|m| (*m, name)).or_else(|| self.type_key(None, name, scope)),
        }
    }

    /// The declaration a type name names in `scope`. A qualified `M.T` is
    /// `T` as module `M` sees it: its own, or one it reaches, as CORE's
    /// `Opt` is `O.Opt` under `$ @import O = ARESxOPT`.
    /// See Note [Names qualified by a module].
    fn type_key(&self, module: Option<StrId>, name: StrId, scope: &Scope) -> Option<Key> {
        let homes = &self.homes[scope.unit];
        let own = self.comp.units[scope.unit].checker.module_name();
        let module = match module {
            Some(q) => {
                let m = *homes.modules.get(&q)?;
                if self.index.contains_key(&(m, name)) {
                    m
                } else {
                    let seen = |u: usize| (self.comp.units[u].checker.module_name() == m).then(|| self.homes[u].types.get(&name).copied()).flatten();
                    (0..self.comp.units.len()).find_map(seen)?
                }
            }
            None if self.index.contains_key(&(own, name)) => own,
            None => *homes.types.get(&name).or_else(|| homes.values.get(&name))?,
        };
        Some((module, name))
    }

    /// The union constructor `e`, `M.T.Tag` or `.Tag`, belongs to: the one
    /// it names, or the one the checker found its type to be.
    fn variant_key(&self, e: Aol<Expr>, module: Option<StrId>, ty: Option<StrId>, scope: &Scope) -> Out<Key> {
        let Some(ty) = ty else {
            let checker = self.comp.units[scope.unit].checker;
            let t = checker.expr_ty(e).ok_or("a constructor whose type the checker did not record")?;
            let types = checker.types();
            let mut head = t;
            while let TypeNode::App(f, _) = types.node(head) {
                head = f;
            }
            let TypeNode::Con(name) = types.node(head) else { return Err("a constructor whose type the checker left open".into()) };
            return self.type_key(None, name, scope).ok_or_else(|| format!("the type `{name}`, which no module in scope declares"));
        };
        self.type_key(module, ty, scope).ok_or_else(|| format!("the type `{ty}`, which no module in scope declares"))
    }

    // ## Declared types

    /// A declared type's signature, with a universe to be set by
    /// [`Self::at_level`], its parameters' names, the universe it states,
    /// and its universe by its parameters' levels, from the checker's closed
    /// form. See Note [Declared types at every level].
    fn data_signature(&mut self, key: Key, sig: Aol<Expr>, scope: &Scope) -> Out<(Raw, Vec<StrId>, Option<u32>, Option<Universe>)> {
        if self.ast().ctx_params.get(sig).is_some() {
            return Err("a declaration with `&` parameters".into());
        }
        let closed = self.comp.units[scope.unit].checker.declared_level(key.1).cloned();
        let mut cur = sig;
        let mut params = Vec::new();
        let mut inner = scope.clone();
        let mut levels: Vec<Name> = Vec::new();
        let mut param_levels: Vec<Option<RawLevel>> = Vec::new();
        while let Expr::Arrow { binder, from, effect, to } = self.ast().expr(cur) {
            let (binder, from, to) = (*binder, *from, *to);
            if effect.is_some() {
                return Err("an effectful arrow in a declaration's signature".into());
            }
            let i = params.len();
            let name = binder.unwrap_or_else(|| StrId::intern("_"));
            let level = match closed.as_ref().and_then(|c| c.params.get(i)) {
                Some(ParamLevel::Stated(n)) => Some(RawLevel::Num(*n)),
                Some(ParamLevel::Free { at_most: None }) => {
                    let l: Name = format!("u.{}", if name.as_str() == "_" { i.to_string() } else { name.to_string() }).into();
                    levels.push(l.clone());
                    Some(level_above(&l, self.expr_span(from)))
                }
                Some(ParamLevel::Free { at_most: Some(_) }) => return Err("a parameter whose level the declaration's stated universe bounds".into()),
                Some(ParamLevel::Like(j)) => param_levels.get(*j).cloned().flatten(),
                Some(ParamLevel::Other) | None => None,
            };
            let dom = match &level {
                Some(l) => raw(RawKind::Sort(l.clone()), self.expr_span(from)),
                None => self.type_expr(from, &inner)?,
            };
            param_levels.push(level);
            params.push((name, dom, self.expr_span(cur)));
            inner.locals.extend(binder.map(|b| (b, Name::from(b.as_str()))));
            cur = to;
        }
        if closed.is_none() && self.ast().level_params.get(sig).is_some() {
            return Err("a declaration with level parameters the checker gave no universe".into());
        }
        let stated = match self.ast().expr(cur) {
            Expr::Var { module: None, name } if matches!(name.as_str(), "@Type" | "@Class") => None,
            _ if closed.is_some() => None,
            _ => match self.type_expr(cur, &inner)?.kind {
                RawKind::Sort(RawLevel::Num(n)) => Some(n),
                _ => return Err("a declaration whose universe is not a number".into()),
            },
        };
        let universe = match closed {
            Some(c) => {
                // Each part is a level of 1 or more, written one below, so the
                // universe is a successor, `@Type (@max a b + 1)`, as the
                // universe of a type at those levels is.
                let mut below: Vec<RawLevel> = Vec::new();
                // The least any part is, which `c` need not exceed.
                let mut floor = 0;
                for (i, k) in &c.terms {
                    let Some(Some(p)) = param_levels.get(*i) else { continue };
                    let (part, least) = match p {
                        RawLevel::Num(n) => (RawLevel::Num(n - 1 + k), n + k),
                        RawLevel::Plus(inner, 1) if *k == 0 => ((**inner).clone(), 1),
                        RawLevel::Plus(inner, 1) => (RawLevel::Plus(inner.clone(), *k), 1 + k),
                        _ => return Err("a parameter level of an unexpected shape".into()),
                    };
                    floor = floor.max(least);
                    below.push(part);
                }
                if c.konst > floor {
                    below.insert(0, RawLevel::Num(c.konst - 1));
                }
                let level = below.into_iter().reduce(|a, b| RawLevel::Max(Box::new(a), Box::new(b))).expect("a universe has a part");
                Some(Universe { least: c.konst, level: RawLevel::Plus(Box::new(level), 1), params: levels })
            }
            None => None,
        };
        let names = params.iter().map(|(n, ..)| *n).collect();
        let span = self.expr_span(cur);
        let ty = params
            .into_iter()
            .rev()
            .fold(sort(0, span), |cod, (n, dom, span)| raw(RawKind::Pi(n.as_str().into(), Box::new(dom), Box::new(cod)), span));
        Ok((ty, names, stated, universe))
    }

    /// `ty` with its final universe set to `level`.
    fn at_level(ty: Raw, level: RawLevel) -> Raw {
        match ty.kind {
            RawKind::Pi(n, dom, cod) => raw(RawKind::Pi(n, dom, Box::new(Self::at_level(*cod, level))), ty.span),
            _ => raw(RawKind::Sort(level), ty.span),
        }
    }

    /// Whether a field of type `ty` makes its declaration large: it stores
    /// types, or a value of a large declared type.
    fn stores_types(&self, ty: &Raw) -> bool {
        if ends_in_sort(ty) {
            return true;
        }
        let mut head = ty;
        while let RawKind::App(f, _) = &head.kind {
            head = f;
        }
        matches!(&head.kind, RawKind::Var(n, _) if self.data.values().any(|d| d.name == *n && d.level > 1))
    }

    fn structure(&mut self, key: Key, span: Span, sig: Aol<Expr>, fields: &[(StrId, Aol<Expr>)], scope: &Scope) -> Out<Prepared> {
        let (ty, params, stated, universe) = self.data_signature(key, sig, scope)?;
        let inner = scope.with(params.iter().copied());
        let mut raws: Vec<(Name, Raw)> = Vec::new();
        let mut field_scope = inner.clone();
        for (f, t) in fields {
            let r = self.type_expr(*t, &field_scope)?;
            raws.push((f.as_str().into(), r));
            field_scope.push(*f);
        }
        let least = if raws.iter().any(|(_, r)| self.stores_types(r)) { 2 } else { 1 };
        Ok(Prepared {
            key,
            span,
            ty,
            params,
            ctors: vec![RawConstructor { name: STRUCT_TAG.into(), span, fields: raws, result: None }],
            stated,
            least,
            universe,
            variants: vec![(StrId::intern(STRUCT_TAG), 0, fields.iter().map(|(f, _)| Some(*f)).collect())],
            indexed: false,
            fields: Some(fields.iter().map(|(f, _)| *f).collect()),
        })
    }

    /// Declare a prepared type, alone or as the first of the mutual block
    /// of the types prepared since `mark`; or leave it waiting for the type
    /// it recurses through. See Note [Types that recurse through each other].
    fn declare(&mut self, key: Key, prepared: Out<Prepared>, mark: usize) -> Out<Name> {
        let name = Self::kernel_name(key);
        let prepared = match prepared {
            Ok(p) => p,
            Err(why) => {
                self.abandon(mark, &why);
                return Err(why);
            }
        };
        let at = self.stack.iter().position(|k| *k == key).expect("a type being declared is on the stack");
        let low = self.low.remove(&key).unwrap_or(at);
        if low < at {
            let below = self.stack[at - 1];
            let entry = self.low.entry(below).or_insert(low);
            *entry = (*entry).min(low);
            self.waiting.insert(key, low);
            self.parts.push(prepared);
            return Ok(name);
        }
        let mut block = vec![prepared];
        block.extend(self.parts.drain(mark..));
        for p in &block {
            self.waiting.remove(&p.key);
        }
        // See Note [Declared types at every level].
        let (level, least, level_params) = match block[0].universe.clone() {
            Some(u) if block.iter().all(|p| p.universe.as_ref().is_some_and(|o| o.same(&u))) => (u.level, u.least, u.params),
            Some(_) => {
                let why = "a type of a mutual block whose members' universes differ".to_string();
                self.fail_block(&block, &why);
                return Err(why);
            }
            None => {
                let stated: Vec<u32> = block.iter().filter_map(|p| p.stated).collect();
                let level = match stated.first() {
                    Some(&l) if stated.iter().any(|s| *s != l) => {
                        let why = "a type of a mutual block whose members state different universes".to_string();
                        self.fail_block(&block, &why);
                        return Err(why);
                    }
                    Some(&l) => l,
                    None => block.iter().map(|p| p.least).max().unwrap_or(1),
                };
                (RawLevel::Num(level), level, Vec::new())
            }
        };
        for p in &block {
            self.data.insert(
                p.key,
                Data { name: Self::kernel_name(p.key), variants: p.variants.clone(), level: least, indexed: p.indexed, params: p.params.clone(), ctors: p.ctors.clone() },
            );
        }
        let items: Vec<Item> = block
            .iter()
            .map(|p| Item {
                name: Self::kernel_name(p.key),
                span: p.span,
                level_params: level_params.iter().map(|l| (l.clone(), p.span)).collect(),
                ty: Self::at_level(p.ty.clone(), level.clone()),
                body: ItemBody::Data(p.ctors.clone()),
            })
            .collect();
        if let Err(d) = self.items.check_block(&items) {
            for p in &block {
                self.data.remove(&p.key);
            }
            let why = self.type_rejected(key, d);
            self.fail_block(&block, &why);
            return Err(why);
        }
        for p in &block[1..] {
            self.state.insert(p.key, State::Ready(Self::kernel_name(p.key)));
        }
        for p in &block {
            if let Some(fields) = &p.fields {
                self.projections(p, fields)?;
            }
        }
        Ok(name)
    }

    /// The types prepared since `mark` are not declared, for `why`.
    fn abandon(&mut self, mark: usize, why: &str) {
        let parts: Vec<Prepared> = self.parts.drain(mark.min(self.parts.len())..).collect();
        for p in &parts {
            self.waiting.remove(&p.key);
        }
        self.fail_block(&parts, why);
    }

    fn fail_block(&mut self, block: &[Prepared], why: &str) {
        for p in block {
            if !self.stack.contains(&p.key) {
                self.state.insert(p.key, State::Failed(why.to_string()));
            }
        }
    }

    // Note [Dependent projections]
    //
    // A struct field may stand in the types of the fields after it (#543):
    // `Sized a` holds `len: @Nat` and `items: Vec a len`. The projection of
    // such a field is dependent, as a Sigma type's second projection is,
    // and as Lean and Coq generate a structure's projections: each earlier
    // field its type mentions is that field's projection of the same value,
    //
    //     Sized.items : (a: @Type) -> (s: Sized a) -> let len = Sized.len a s in Vec a len
    //
    // and its body is the match `s |> \ | mk f0 f1 => f1`, whose arm has
    // `Vec a f0`, which is the type at `s = mk f0 f1` once `Sized.len`
    // computes. So `s.items : Vec a s.len`, where the frontend gives it a
    // size nothing names (Frontend-Dependent-Field); a use generic in the
    // size, `to_list s.items` in DEPENDENT_FIELDS, takes either.

    /// `D.f : (params) -> (s: D params) -> F`, by a match, for each field
    /// of a struct. A field whose type mentions earlier fields is a
    /// dependent projection: each earlier field it mentions is that field's
    /// projection of `s`, `let len = D.len params s in Vec a len`.
    /// See Note [Dependent projections].
    fn projections(&mut self, p: &Prepared, field_names: &[StrId]) -> Out<()> {
        let (key, span, ty, params) = (p.key, p.span, &p.ty, &p.params);
        let name = Self::kernel_name(key);
        let raws = &p.ctors[0].fields;
        for (j, (f, field_ty)) in raws.iter().enumerate() {
            let value: Name = "#s".into();
            let applied = params.iter().fold(var(&name, span), |acc, p| app(acc, var(p.as_str(), span)));
            let mut field_ty = field_ty.clone();
            for (k, earlier) in field_names[..j].iter().enumerate().rev() {
                if !self.raw_mentions(&field_ty, earlier.as_str()) {
                    continue;
                }
                let projected = params.iter().fold(var(&format!("{name}.{}", raws[k].0), span), |acc, p| app(acc, var(p.as_str(), span)));
                let projected = app(projected, var(&value, span));
                field_ty = raw(RawKind::Let(earlier.as_str().into(), None, Box::new(projected), Box::new(field_ty)), span);
            }
            let proj_ty = Self::replace_result(ty.clone(), raw(RawKind::Pi(value.clone(), Box::new(applied), Box::new(field_ty)), span));
            let binders: Vec<Name> = (0..raws.len()).map(|i| format!("#f{i}").into()).collect();
            let arm = RawArm {
                pattern: RawPattern::Ctor { data: Some(name.clone()), tag: STRUCT_TAG.into(), fields: binders.iter().map(|b| (None, b.clone())).collect() },
                body: var(&binders[j], span),
                span,
            };
            let matched = raw(RawKind::Match(Box::new(var(&value, span)), vec![arm]), span);
            let body = params
                .iter()
                .map(|p| Name::from(p.as_str()))
                .chain(std::iter::once(value))
                .rev()
                .fold(matched, |b, p| raw(RawKind::Lam(p, None, Box::new(b)), span));
            let level_params = p.universe.as_ref().map_or_else(Vec::new, |u| u.params.iter().map(|l| (l.clone(), span)).collect());
            let proj = Item { name: format!("{name}.{f}").into(), span, level_params, ty: proj_ty, body: ItemBody::Definition(body) };
            self.emit(proj).map_err(|d| self.type_rejected(key, d))?;
        }
        Ok(())
    }

    /// `ty`, a declaration's signature, with its final universe replaced.
    fn replace_result(ty: Raw, result: Raw) -> Raw {
        match ty.kind {
            RawKind::Pi(n, dom, cod) => raw(RawKind::Pi(n, dom, Box::new(Self::replace_result(*cod, result))), ty.span),
            _ => result,
        }
    }

    /// Recursive `let f : ty = value`, lifted to a constant over the locals
    /// it captures: the constant applied to them, which stands for `value`.
    /// See Note [Recursive lets lifted].
    fn lift_let(&mut self, f: &Name, ty: &Raw, value: Raw, scope: &Scope, span: Span) -> Out<Raw> {
        let free = |r: &Raw, out: &mut Vec<Name>| {
            walk_raw(r, &mut |r| {
                if let RawKind::Var(n, _) = &r.kind {
                    if n != f && scope.locals.iter().any(|(_, k)| k == n) && !out.contains(n) {
                        out.push(n.clone());
                    }
                }
            });
        };
        let mut captured = Vec::new();
        free(&value, &mut captured);
        free(ty, &mut captured);
        let mut i = 0;
        while i < captured.len() {
            let t = scope
                .type_of_local(&captured[i])
                .ok_or_else(|| format!("a recursive `let` that captures `{}`, whose type the elaboration does not state", captured[i]))?
                .clone();
            free(&t, &mut captured);
            i += 1;
        }
        // In the order they were bound, so each type sees the locals it uses.
        captured.sort_by_key(|n| scope.locals.iter().rposition(|(_, k)| k == n));
        let tag = self.fresh();
        let name: Name = format!("{}.{}#let.{f}{tag}", scope.owner.0, scope.owner.1).into();
        let level_params = self.level_params.get(&scope.owner).cloned().unwrap_or_default();
        let pi = captured.iter().rev().fold(ty.clone(), |cod, n| {
            raw(RawKind::Pi(n.clone(), Box::new(scope.type_of_local(n).expect("typed above").clone()), Box::new(cod)), span)
        });
        let levels: Vec<LevelArg> = level_params.iter().map(|(l, _)| LevelArg { name: l.clone(), level: RawLevel::Name(l.clone(), span), span }).collect();
        let applied = captured.iter().fold(raw(RawKind::Var(name.clone(), levels), span), |acc, n| app(acc, var(n, span)));
        let body = raw(RawKind::Let(f.clone(), Some(Box::new(ty.clone())), Box::new(applied.clone()), Box::new(value)), span);
        let body = captured.iter().rev().fold(body, |b, n| raw(RawKind::Lam(n.clone(), None, Box::new(b)), span));
        let constant = Item { name: name.clone(), span, level_params: level_params.clone(), ty: pi.clone(), body: ItemBody::Axiom };
        let body_item = Item { name: format!("{name}#body").into(), span, level_params, ty: pi, body: ItemBody::Definition(body) };
        let lifted = self.emit(constant).and_then(|()| self.emit(body_item));
        lifted.map_err(|d| format!("a recursive `let` the kernel does not check lifted: {}", d.root().msg))?;
        self.lifted.insert(scope.owner);
        Ok(applied)
    }

    fn raw_mentions(&self, r: &Raw, name: &str) -> bool {
        let mut found = false;
        walk_raw(r, &mut |r| {
            if let RawKind::Var(n, _) = &r.kind {
                found |= &**n == name;
            }
        });
        found
    }

    fn union(&mut self, key: Key, span: Span, sig: Aol<Expr>, variants: &[frontend::VariantDecl], scope: &Scope) -> Out<Prepared> {
        let (ty, params, stated, universe) = self.data_signature(key, sig, scope)?;
        let inner = scope.with(params.iter().copied());
        let mut ctors = Vec::new();
        let mut shapes = Vec::new();
        for v in variants {
            let mut fields: Vec<(Name, Raw)> = Vec::new();
            let mut at = inner.clone();
            for f in self.ast().slice(v.ctx) {
                fields.push((f.name.as_str().into(), self.type_expr(f.ty, &at)?));
                at.push(f.name);
            }
            let ctx_count = fields.len();
            let mut payload = Vec::new();
            match &v.payload {
                Payload::None => {}
                Payload::Bare(t) => {
                    fields.push(("_".into(), self.type_expr(*t, &at)?));
                    payload.push(None);
                }
                Payload::Fields(fs) => {
                    for f in self.ast().slice(*fs) {
                        fields.push((f.name.map_or("_".into(), |n| n.as_str().into()), self.type_expr(f.ty, &at)?));
                        payload.push(f.name);
                        if let Some(n) = f.name {
                            at.push(n);
                        }
                    }
                }
            }
            let result = v.result.map(|r| self.type_expr(r, &at)).transpose()?;
            ctors.push(RawConstructor { name: v.tag.as_str().into(), span: v.tag_span, fields, result });
            shapes.push((v.tag, ctx_count, payload));
        }
        let least = if ctors.iter().flat_map(|c| &c.fields).any(|(_, r)| self.stores_types(r)) { 2 } else { 1 };
        let indexed = variants.iter().any(|v| v.result.is_some());
        Ok(Prepared { key, span, ty, params, ctors, stated, least, universe, variants: shapes, indexed, fields: None })
    }

    /// After `let x = value`, bound last in `inner`: remember the value
    /// the frontend evaluates `value` to in a type, when it does.
    // Rule [Frontend-Let-Transparent]
    fn remember_static(&mut self, value: Aol<Expr>, inner: &mut Scope, outer: &Scope) {
        if let Some(v) = self.static_value(value, outer) {
            inner.statics.push((inner.locals.len() - 1, v));
        }
    }

    /// Expression `e` as the frontend evaluates it in a type, when it is a
    /// size (a numeral, a sum or product of sizes), a comparison of sizes,
    /// a boolean constant, or a local bound to one.
    fn static_value(&mut self, e: Aol<Expr>, scope: &Scope) -> Option<Raw> {
        let span = self.expr_span(e);
        match self.ast().expr(e) {
            Expr::Int(n) if *n >= 0 => Some(raw(RawKind::Nat(*n as u64), span)),
            Expr::Bool(b) => {
                self.ensure_bool();
                Some(var(if *b { "true" } else { "false" }, span))
            }
            Expr::BinOp { op, lhs, rhs } if matches!(op.as_str(), "+" | "*" | "<" | "<=" | ">" | ">=" | "==" | "!=") => {
                let (l, r) = (self.static_value(*lhs, scope)?, self.static_value(*rhs, scope)?);
                Some(raw(RawKind::Operator(op.as_str().into(), vec![l, r]), span))
            }
            Expr::Var { module: None, name } => scope.let_static(*name).cloned(),
            _ => None,
        }
    }

    // ## Types

    /// The function type from `dom` to `cod`, a computation when `effect`
    /// names an effect.
    fn arrow(&mut self, binder: Option<StrId>, dom: Raw, effect: Option<&EffectRow>, mut cod: Raw, scope: &Scope, span: Span) -> Out<Raw> {
        if let Some(row) = effect {
            if !self.ast().slice(row.entries).is_empty() || row.tail.is_some() {
                let row = self.written_row(row, scope, span)?;
                cod = self.computation(row, cod, span)?;
            }
        }
        let name: Name = binder.map_or("_".into(), |b| b.as_str().into());
        Ok(raw(RawKind::Pi(name, Box::new(dom), Box::new(cod)), span))
    }

    /// An expression standing where a type does, read as the frontend reads
    /// one: a capitalized or qualified name is a type and a lowercase one a
    /// variable, a local `let` the frontend evaluates is its value, `{a, b}`
    /// is a product and `{}` the unit type, `@Tensor n T` a tensor, a numeral,
    /// `+` and `*` sizes, and a `let` or an applied lambda binds its names to
    /// types. Any other expression is read as a term.
    fn type_expr(&mut self, e: Aol<Expr>, scope: &Scope) -> Out<Raw> {
        let span = self.expr_span(e);
        if let Some(level) = self.universes.get(&e) {
            return Ok(raw(RawKind::Sort(level.clone()), span));
        }
        let ast = self.ast();
        if let Expr::Var { module: None, name } = ast.expr(e) {
            if let Some(value) = scope.let_static(*name) {
                return Ok(value.clone());
            }
            if scope.is_local(*name) {
                return Ok(var(scope.local(*name).expect("a local"), span));
            }
        }
        if let Some(name) = ast.type_var(e) {
            if self.value_key(Some(e), None, name, scope).is_ok() {
                return self.expr(e, scope);
            }
            return Err(format!("the type variable `{name}`"));
        }
        if let Some((module, name)) = ast.type_con(e) {
            return self.type_name(module, name, scope, span);
        }
        if let Some((size, elem)) = ast.tensor_parts(e) {
            let tensor = self.machine_type("@Tensor", span)?;
            return Ok(app(app(tensor, self.type_expr(size, scope)?), self.type_expr(elem, scope)?));
        }
        match ast.expr(e) {
            Expr::Unit => self.unit_type(span),
            Expr::Tuple(items) => {
                let items: Vec<Raw> = ast.slice(*items).iter().map(|t| self.type_expr(*t, scope)).collect::<Out<_>>()?;
                self.product(items, span)
            }
            Expr::Int(n) if *n >= 0 => Ok(raw(RawKind::Nat(n.unsigned_abs()), span)),
            Expr::BinOp { op, lhs, rhs } if matches!(op.as_str(), "+" | "*") => {
                Ok(raw(RawKind::Operator(op.as_str().into(), vec![self.type_expr(*lhs, scope)?, self.type_expr(*rhs, scope)?]), span))
            }
            Expr::Splice(_) => Err("a splice".into()),
            Expr::Let { binding, body } if matches!(ast.pat(binding.pat), Pattern::Var(_)) => {
                let name = self.binder(binding.pat)?;
                self.type_lets(&[(name, binding.value)], *body, scope, span)
            }
            Expr::App(f, a) if ast.is_name(*f, "@Type") => match ast.expr(*a) {
                Expr::Int(n) => Ok(sort(u32::try_from(*n).map_err(|_| "a universe too large")?, span)),
                _ => Err("a universe at a level variable (#538)".into()),
            },
            Expr::App(..) if self.alias_use(e, scope).is_some() => {
                let (key, args) = self.alias_use(e, scope).expect("an alias use");
                self.unfold_alias(key, &args, scope)
            }
            Expr::App(..) => {
                let (head, args) = ast.spine(e);
                if args.iter().any(|a| matches!(ast.expr(*a), Expr::CtxArg(_))) {
                    return self.expr(e, scope);
                }
                let Expr::Lambda { params, body } = ast.expr(head) else {
                    let mut acc = self.type_expr(head, scope)?;
                    for a in args {
                        acc = app(acc, self.type_expr(a, scope)?);
                    }
                    return Ok(acc);
                };
                let params = ast.slice(*params).to_vec();
                if params.len() > args.len() || !params.iter().all(|p| matches!(ast.pat(p.pat), Pattern::Var(_))) {
                    return self.expr(e, scope);
                }
                let bound: Vec<(StrId, Aol<Expr>)> = params.iter().zip(&args).map(|(p, a)| Ok((self.binder(p.pat)?, *a))).collect::<Out<_>>()?;
                let mut acc = self.type_lets(&bound, *body, scope, span)?;
                for a in &args[params.len()..] {
                    acc = app(acc, self.type_expr(*a, scope)?);
                }
                Ok(acc)
            }
            _ => self.expr(e, scope),
        }
    }

    /// `body` read as a type under `let`s binding each name to its value,
    /// each value read as a type where the `let`s start.
    fn type_lets(&mut self, bound: &[(StrId, Aol<Expr>)], body: Aol<Expr>, scope: &Scope, span: Span) -> Out<Raw> {
        let mut values = Vec::new();
        for &(_, v) in bound {
            values.push(self.type_expr(v, scope)?);
        }
        let mut inner = scope.clone();
        let names: Vec<Name> = bound.iter().map(|&(n, _)| inner.bind(n)).collect();
        let body = self.type_expr(body, &inner)?;
        Ok(names.into_iter().zip(values).rev().fold(body, |b, (n, v)| raw(RawKind::Let(n, None, Box::new(v), Box::new(b)), span)))
    }

    /// The product of `items`, `{a, b}`, nested pairs ending in the unit type.
    fn product(&mut self, items: Vec<Raw>, span: Span) -> Out<Raw> {
        let end = self.unit_type(span)?;
        Ok(items.into_iter().rev().fold(end, |acc, t| raw(RawKind::Sigma("_".into(), Box::new(t), Box::new(acc)), span)))
    }

    /// A saturated use of a type-level function with a parameter at any
    /// level, `Future s`: its definition and arguments.
    /// See Note [Type-level functions unfolded].
    fn alias_use(&self, ty: Aol<Expr>, scope: &Scope) -> Option<(Key, Vec<Aol<Expr>>)> {
        let (head, args) = self.ast().spine(ty);
        let (module, name) = self.ast().type_con(head)?;
        if module.is_none() && scope.is_local(name) {
            return None;
        }
        let key = self.type_key(module, name, scope)?;
        let &(_, AstItem::Alias { params, sig, .. }, _) = self.index.get(&key)? else { return None };
        if self.ast().slice(*params).len() != args.len() || !self.has_free_universe(*sig) {
            return None;
        }
        Some((key, args))
    }

    /// Whether a type-level function's signature takes a type at any level.
    fn has_free_universe(&self, sig: Aol<Expr>) -> bool {
        let mut cur = sig;
        while let Expr::Arrow { from, to, .. } = self.ast().expr(cur) {
            if self.ast().is_name(*from, "@Type") {
                return true;
            }
            cur = *to;
        }
        false
    }

    /// The body of type-level function `key` with `args` for its parameters.
    fn unfold_alias(&mut self, key: Key, args: &[Aol<Expr>], scope: &Scope) -> Out<Raw> {
        let &(unit, AstItem::Alias { params, ty: body, .. }, _) = &self.index[&key] else { unreachable!("an alias") };
        let params = self.ast().slice(*params).to_vec();
        let mut inner = Scope {
            unit,
            locals: Vec::new(),
            owner: scope.owner,
            vars: Default::default(),
            levels: Default::default(),
            refined: false,
            labels: Vec::new(),
            row: None,
            statics: Vec::new(),
            types: Vec::new(),
        };
        for (p, a) in params.iter().zip(args) {
            let value = self.type_expr(*a, scope)?;
            inner.push(*p);
            inner.statics.push((inner.locals.len() - 1, value));
        }
        self.type_expr(*body, &inner)
    }

    /// A type named in `scope`.
    fn type_name(&mut self, module: Option<StrId>, name: StrId, scope: &Scope, span: Span) -> Out<Raw> {
        let text = name.as_str();
        if module.is_none() {
            match text {
                "@Type" | "@Class" => return Ok(sort(1, span)),
                "@Nat" | "@Int" => return Ok(var(text, span)),
                "@Row" => return self.row_type(span),
                "@Effect" => {
                    self.row_type(span)?;
                    return Ok(var(LABEL, span));
                }
                // CORE declares the blessed interfaces, `@IIndex` and the rest.
                _ if text.starts_with('@') && self.index.contains_key(&(StrId::intern(CORE), name)) => {
                    return self.reference((StrId::intern(CORE), name), scope).map(|n| var(&n, span));
                }
                _ if text.starts_with('@') => return self.machine_type(text, span),
                _ => {}
            }
        }
        let key = self.type_key(module, name, scope).ok_or_else(|| format!("the type `{name}`, which no module in scope declares"))?;
        self.reference(key, scope).map(|n| var(&n, span))
    }

    /// The kernel's name for `key`, used from `scope`.
    fn reference(&mut self, key: Key, scope: &Scope) -> Out<Name> {
        if key == scope.owner {
            return Ok(Self::kernel_name(key));
        }
        self.require(key).map_err(|why| format!("uses `{}`, which the kernel cannot state: {why}", key.1))
    }

    // ## Terms

    fn expr(&mut self, e: Aol<Expr>, scope: &Scope) -> Out<Raw> {
        // A value the checker promoted to a record, as the desugarer wraps
        // it. See Note [Records as nested pairs].
        if let Some(names) = self.comp.resolved.promotions.get(&e) {
            let span = self.expr_span(e);
            return self.promoted(e, names, scope, span, &mut |elab, x| elab.expr_unpromoted(x, scope));
        }
        self.expr_unpromoted(e, scope)
    }

    /// Expression `e`, which the checker did not promote, or a part of one
    /// it did.
    fn expr_unpromoted(&mut self, e: Aol<Expr>, scope: &Scope) -> Out<Raw> {
        let span = self.expr_span(e);
        let resolved = self.comp.resolved;
        match self.ast().expr(e) {
            Expr::Int(_) | Expr::Str(_) | Expr::Real(_) if resolved.literal_hooks.contains_key(&e) => {
                let f = self.hook(e, scope, span)?.expect("a literal hook");
                let payload = match self.ast().expr(e) {
                    Expr::Int(n) if *n < 0 => raw(RawKind::Operator("neg".into(), vec![raw(RawKind::Nat(n.unsigned_abs()), span)]), span),
                    Expr::Int(n) => raw(RawKind::Ann(Box::new(raw(RawKind::Nat(n.unsigned_abs()), span)), Box::new(var("@Int", span))), span),
                    Expr::Str(s) => {
                        let ty = self.machine_type("@Str", span)?;
                        self.postulate(&format!("@Str {:?}", s.as_str()), ty, span)?
                    }
                    Expr::Real(x) => {
                        let ty = self.machine_type("@Float64", span)?;
                        self.postulate(&format!("@Float64 {x:?}"), ty, span)?
                    }
                    _ => unreachable!("a literal"),
                };
                let built = self.annotate(e, app(f, payload), scope);
                self.quotation(e, built, scope, span)
            }
            Expr::Int(n) => match self.machine_literal_type(e, scope) {
                Some(ty) => {
                    let ty_raw = self.machine_type(ty, span)?;
                    self.postulate(&format!("{ty} {n}"), ty_raw, span)
                }
                None if *n < 0 => Ok(raw(RawKind::Operator("neg".into(), vec![raw(RawKind::Nat(n.unsigned_abs()), span)]), span)),
                // A numeral infers as a `@Nat`: one the checker typed `@Int`
                // says so where nothing else fixes it.
                None if self.literal_is_int(e, scope) => {
                    Ok(raw(RawKind::Ann(Box::new(raw(RawKind::Nat(n.unsigned_abs()), span)), Box::new(var("@Int", span))), span))
                }
                None => Ok(raw(RawKind::Nat(n.unsigned_abs()), span)),
            },
            Expr::Bool(b) => {
                self.ensure_bool();
                Ok(var(if *b { "true" } else { "false" }, span))
            }
            Expr::Unit => self.unit_value(span),
            Expr::Str(s) => {
                let ty = self.machine_type("@Str", span)?;
                self.postulate(&format!("@Str {:?}", s.as_str()), ty, span)
            }
            Expr::Real(x) => {
                let name = self.machine_literal_type(e, scope).unwrap_or("@Float64");
                let ty = self.machine_type(name, span)?;
                self.postulate(&format!("{name} {x:?}"), ty, span)
            }
            Expr::Arrow { binder, from, effect, to } => {
                let dom = self.type_expr(*from, scope)?;
                let cod = self.type_expr(*to, &scope.with(*binder))?;
                self.arrow(*binder, dom, effect.as_ref(), cod, scope, span)
            }
            Expr::RecordType { fields, tail } => {
                let mut entries = Vec::new();
                for f in self.ast().slice(*fields).to_vec() {
                    entries.push((f.name, self.type_expr(f.ty, scope)?));
                }
                self.written_record(entries, *tail, scope, span)
            }
            Expr::Var { module: None, name } if scope.is_local(*name) => Ok(var(scope.local(*name).expect("a local"), span)),
            Expr::Var { module, name } if !resolved.blessed_sites.contains_key(&e) && self.names_type(*module, *name, scope) => {
                self.type_name(*module, *name, scope, span)
            }
            Expr::Var { module, name } => self.global(e, *module, *name, scope, span),
            Expr::App(f, a) if matches!(self.ast().expr(*f), Expr::Var { module: None, name } if name.as_str() == "@Type") => {
                match self.ast().expr(*a) {
                    Expr::Int(n) => Ok(sort(u32::try_from(*n).map_err(|_| "a universe too large")?, span)),
                    _ => Err("a universe at a level variable (#538)".into()),
                }
            }
            Expr::App(..) => {
                let mut args = Vec::new();
                let mut head = e;
                while let Expr::App(f, a) = self.ast().expr(head) {
                    args.push(*a);
                    head = *f;
                }
                args.reverse();
                if let Some(prim) = self.primitive(e, head, &args, scope, span)? {
                    return Ok(prim);
                }
                let mut acc = self.expr(head, scope)?;
                let explicit: Vec<Aol<Expr>> = args.into_iter().filter(|a| !matches!(self.ast().expr(*a), Expr::CtxArg(_))).collect();
                let domains: Vec<Option<Type>> = self.domains(head, explicit.len(), scope).collect();
                // The resolution holds the `&{..}` arguments' instances, and
                // the kernel infers the types and sizes it gives.
                for (a, dom) in explicit.into_iter().zip(domains) {
                    let v = self.expr(a, scope)?;
                    acc = app(acc, self.argument(v, a, dom, scope)?);
                }
                Ok(acc)
            }
            Expr::BinOp { op, lhs, rhs } => match op.as_str() {
                "~" => Ok(raw(RawKind::Eq(Box::new(self.expr(*lhs, scope)?), Box::new(self.expr(*rhs, scope)?)), span)),
                "|>" => self.apply(*rhs, *lhs, scope, span),
                "<|" => self.apply(*lhs, *rhs, scope, span),
                _ if self.folded_operator(e, *op) => {
                    let args = vec![self.expr(*lhs, scope)?, self.expr(*rhs, scope)?];
                    Ok(raw(RawKind::Operator(op.as_str().into(), args), span))
                }
                _ => {
                    let head = self.global(e, None, *op, scope, span)?;
                    let l = self.expr(*lhs, scope)?;
                    let r = self.expr(*rhs, scope)?;
                    Ok(app(app(head, l), r))
                }
            },
            Expr::UnOp { op, operand } if self.folded_operator(e, *op) => {
                let name = if op.as_str() == "-" { "neg" } else { op.as_str() };
                Ok(raw(RawKind::Operator(name.into(), vec![self.expr(*operand, scope)?]), span))
            }
            Expr::UnOp { op, operand } => {
                let head = self.global(e, None, *op, scope, span)?;
                Ok(app(head, self.expr(*operand, scope)?))
            }
            Expr::If { cond, then, alt } => Ok(raw(
                RawKind::If(Box::new(self.expr(*cond, scope)?), Box::new(self.expr(*then, scope)?), Box::new(self.expr(*alt, scope)?)),
                span,
            )),
            Expr::Lambda { params, body } => self.lambda(e, self.ast().slice(*params), *body, scope, span),
            Expr::Let { binding, body } if self.binder(binding.pat).is_err() => {
                let value = self.expr(binding.value, scope)?;
                let value = match binding.sig {
                    Some(t) if !self.written_hole(t) => raw(RawKind::Ann(Box::new(value), Box::new(self.type_expr(t, scope)?)), span),
                    _ => self.annotate(binding.value, value, scope),
                };
                self.destructure(vec![value], vec![binding.pat], *body, scope, span)
            }
            Expr::Let { binding, body } => {
                let name = self.binder(binding.pat)?;
                let ann = match binding.sig {
                    Some(t) if !self.written_hole(t) => Some(Box::new(self.type_expr(t, scope)?)),
                    _ => self.type_of(binding.value, scope).map(Box::new),
                };
                let mut inner = scope.clone();
                let kernel = inner.bind(name);
                if let Some(t) = &ann {
                    inner.typed(&kernel, t);
                }
                let mut value = self.expr(binding.value, &inner)?;
                self.remember_static(binding.value, &mut inner, scope);
                if self.raw_mentions(&value, &kernel) {
                    let ty = ann.as_deref().ok_or("a recursive `let` whose type the checker did not record")?;
                    value = self.lift_let(&kernel, ty, value, scope, span)?;
                }
                let body = self.expr(*body, &inner)?;
                Ok(raw(RawKind::Let(kernel, ann, Box::new(value), Box::new(body)), span))
            }
            Expr::Ascribe { expr, ty } if self.written_hole(*ty) => {
                let inner = self.expr(*expr, scope)?;
                Ok(self.annotate(e, inner, scope))
            }
            Expr::Ascribe { expr, ty } => Ok(raw(RawKind::Ann(Box::new(self.expr(*expr, scope)?), Box::new(self.type_expr(*ty, scope)?)), span)),
            Expr::Tuple(items) => {
                let items: Vec<Raw> = self.ast().slice(*items).iter().map(|t| self.expr(*t, scope)).collect::<Out<_>>()?;
                // `{A, B}` where the checker found a type is the type of tuples.
                if self.is_type_term(e, scope) {
                    let end = self.unit_type(span)?;
                    return Ok(items.into_iter().rev().fold(end, |acc, t| raw(RawKind::Sigma("_".into(), Box::new(t), Box::new(acc)), span)));
                }
                // A tuple read with no type is the type of tuples, so a
                // value tuple carries the checker's.
                let end = self.unit_value(span)?;
                let tuple = items.into_iter().rev().fold(end, |acc, t| raw(RawKind::Tuple(Box::new(t), Box::new(acc)), span));
                Ok(self.annotate(e, tuple, scope))
            }
            Expr::Field { record, name } => {
                let outer = self.projected.replace(*record);
                let r = self.expr(*record, scope);
                self.projected = outer;
                let r = r?;
                // A tuple written out is a pair only against a type.
                let r = if matches!(self.ast().expr(*record), Expr::Tuple(_)) { self.annotate(*record, r, scope) } else { r };
                match name.as_str().parse::<usize>() {
                    Ok(i) => {
                        let rest = (0..i).fold(r, |acc, _| raw(RawKind::Snd(Box::new(acc)), span));
                        Ok(raw(RawKind::Fst(Box::new(rest)), span))
                    }
                    Err(_) => match self.record_field(*record, &r, *name, scope, span) {
                        Some(projected) => projected,
                        None => Ok(raw(RawKind::Field(Box::new(r), name.as_str().into()), span)),
                    },
                }
            }
            // See Note [Names qualified by a module].
            Expr::Variant { ty: Some(m), fields, .. } if resolved.struct_lit_names.contains_key(&e) => {
                let name = resolved.struct_lit_names[&e];
                let key = self.type_key(Some(*m), name, scope).ok_or_else(|| format!("the type `{m}.{name}`, which no module in scope declares"))?;
                self.reference(key, scope)?;
                self.construct(e, key, StrId::intern(STRUCT_TAG), self.ast().slice(*fields), scope, span)
            }
            Expr::Variant { module, ty, tag, fields } => {
                let key = self.variant_key(e, *module, *ty, scope)?;
                self.reference(key, scope)?;
                self.construct(e, key, *tag, self.ast().slice(*fields), scope, span)
            }
            Expr::StructLit { ty, fields, spread: None } => {
                let name = ty.or_else(|| resolved.struct_lit_names.get(&e).copied()).ok_or("a struct literal of no named type")?;
                let key = self.type_key(None, name, scope).ok_or_else(|| format!("the type `{name}`, which no module in scope declares"))?;
                self.reference(key, scope)?;
                self.construct(e, key, StrId::intern(STRUCT_TAG), self.ast().slice(*fields), scope, span)
            }
            Expr::Record { fields, extend: None, update: None } if resolved.struct_lit_names.contains_key(&e) => {
                let name = resolved.struct_lit_names[&e];
                let key = self.type_key(None, name, scope).ok_or_else(|| format!("the type `{name}`, which no module in scope declares"))?;
                self.reference(key, scope)?;
                self.construct(e, key, StrId::intern(STRUCT_TAG), self.ast().slice(*fields), scope, span)
            }
            Expr::StructLit { ty, fields, spread: Some(base) } => {
                let checker = self.comp.units[scope.unit].checker;
                let key = match ty {
                    Some(name) => self.type_key(None, *name, scope),
                    None => checker.expr_ty(e).and_then(|t| self.struct_key_of(t, scope)),
                };
                let key = key.ok_or("a struct update of no named type")?;
                self.reference(key, scope)?;
                let fields = self.ast().slice(*fields).to_vec();
                self.struct_update(e, key, &fields, *base, scope, span)
            }
            Expr::Record { fields, extend, update } => {
                let fields = self.ast().slice(*fields).to_vec();
                let base_e = extend.or(*update);
                // `{ .f = v | s }` on a struct is that struct updated.
                let struct_key = self.comp.units[scope.unit].checker.expr_ty(e).and_then(|t| self.struct_key_of(t, scope));
                if let (Some(key), Some(b)) = (struct_key, update) {
                    self.reference(key, scope)?;
                    return self.struct_update(e, key, &fields, *b, scope, span);
                }
                let mut values = Vec::new();
                for f in &fields {
                    let FieldInit::Named { name, value } = f else { return Err("a record literal with a positional field".into()) };
                    values.push((*name, self.expr(*value, scope)?));
                }
                let base = match base_e {
                    Some(b) => Some((b, self.expr(b, scope)?, update.is_some())),
                    None => None,
                };
                self.record_literal(e, values, base, scope, span)
            }
            Expr::Match { .. } => Err("a match on several values".into()),
            // See Note [Tensor literals as cons cells].
            _ if resolved.tensor_exprs.contains(&e) => self.tensor_literal(e, scope, span, None),
            Expr::List(items) => self.sequence(e, *items, scope, span, None),
            Expr::Range { lo, hi } => self.range(e, *lo, *hi, scope, span, None),
            Expr::Slice { recv, slots } => self.slice(e, *recv, *slots, scope, span, None),
            // See Note [Compiler-provided terms as postulates].
            Expr::Array { size } => {
                let alloc = self.array_alloc(span)?;
                Ok(app(alloc, self.expr(*size, scope)?))
            }
            // The reading the checker chose, written out by the parser.
            Expr::Interp { .. } if resolved.interp_quoted.contains(&e) => Err("an interpolated string quoted as code".into()),
            Expr::Interp { default, target, .. } => {
                let chosen = if resolved.interp_targets.contains(&e) { *target } else { *default };
                let code = self.expr(chosen, scope)?;
                self.quotation(e, code, scope, span)
            }
            Expr::Handle { body, handler: None } => self.expr(*body, scope),
            Expr::Handle { body, handler: Some(handler) } => self.handle(e, *body, handler, scope),
            Expr::Splice(_) => Err("a splice".into()),
            Expr::Extern { .. } | Expr::Builtin => Err("an extern".into()),
            Expr::CtxArg(_) => Err("a `&{..}` argument outside an application".into()),
        }
    }

    /// `code`, built for literal or interpolated string `site`, as the
    /// desugarer builds it: a quotation, a string the checker built as
    /// `@Code`, is marked as written in this module, `@quote "M" code`.
    fn quotation(&mut self, site: Aol<Expr>, code: Raw, scope: &Scope, span: Span) -> Out<Raw> {
        if !self.comp.resolved.quotations.contains(&site) {
            return Ok(code);
        }
        let quote = self.reference((StrId::intern(CORE), StrId::intern("@quote")), scope)?;
        let module = self.comp.units[scope.unit].checker.module_name();
        let str_ty = self.machine_type("@Str", span)?;
        let module = self.postulate(&format!("@Str {:?}", module.as_str()), str_ty, span)?;
        Ok(app(app(var(&quote, span), module), code))
    }

    /// The interface field the checker resolved for literal, range or
    /// slice `site`: the instance's field, `None` without one.
    fn hook(&mut self, site: Aol<Expr>, scope: &Scope, span: Span) -> Out<Option<Raw>> {
        let Some(hook) = self.comp.resolved.literal_hooks.get(&site) else { return Ok(None) };
        let result = self.comp.units[scope.unit].checker.expr_ty(site);
        self.hook_field(hook, result, false, scope, span).map(Some)
    }

    /// The field of blessed instance `hook`, its own type fields solved from
    /// `t`, the type at the interface's last parameter, or with `first`
    /// at its first.
    fn hook_field(&mut self, hook: &frontend::typing::resolved::HookImpl, t: Option<Type>, first: bool, scope: &Scope, span: Span) -> Out<Raw> {
        let named = match &hook.ctx {
            CtxVal::Bare(name) if !scope.is_local(*name) => Some(self.value_key(None, None, *name, scope)?),
            CtxVal::Qualified { module, name } => Some((*module, *name)),
            _ => None,
        };
        let instance = match (named, t) {
            (Some(key), Some(t)) => {
                let kname = self.reference(key, scope)?;
                let profile = self.profiles.get(&key).cloned().unwrap_or_default();
                let solutions = self.hook_solutions(key, t, first, &profile, scope);
                self.with_ctx(var(&kname, span), &profile, &solutions, None, scope, span)?
            }
            _ => self.ctx_value(&hook.ctx, scope, span)?,
        };
        Ok(raw(RawKind::Field(Box::new(instance), hook.field.as_str().into()), span))
    }

    /// The type fields of hook instance `key` that its use at type `t`
    /// fixes. A blessed interface's last parameter is the type the literal,
    /// range or slice builds, so the instance's written last argument,
    /// walked beside `t`, gives them: `impl_ISeqLit_for_List` at `List @Int`
    /// has `t = @Int`. A sequence view's first parameter is the sequence it
    /// views (`first`). The kernel infers no field under the projection.
    fn hook_solutions(&mut self, key: Key, t: Type, first: bool, profile: &[(StrId, Solved)], scope: &Scope) -> HashMap<StrId, Raw> {
        let mut out = HashMap::new();
        let Some(&(_, AstItem::Def { sig: Some(sig), .. }, _)) = self.index.get(&key) else { return out };
        let Expr::App(head, last) = self.ast().expr(*sig) else { return out };
        let (mut head, mut last) = (*head, *last);
        if first {
            while let Expr::App(h, a) = self.ast().expr(head) {
                (head, last) = (*h, *a);
            }
        }
        let wanted: Vec<StrId> = profile.iter().filter(|(_, s)| *s == Solved::Unified).map(|(n, _)| *n).collect();
        let mut found = Vec::new();
        self.walk_solutions(last, t, &wanted, scope, &mut found, &mut Vec::new());
        for (name, t) in found {
            if let (false, Ok(r)) = (out.contains_key(&name), self.frontend_type(t, scope)) {
                out.insert(name, r);
            }
        }
        out
    }

    /// The type fields of instance `key` that its blessed site of type `t`
    /// fixes (`v.[i]`, `1.2i`). The interface's one field, walked beside
    /// `t`, gives each interface parameter, and the instance's written
    /// argument for that parameter, walked beside it, the instance's own
    /// fields: `index : s -> i -> t` at `@Tensor 3 @Int -> @Int -> @Int`
    /// gives `s`, and `impl_IIndex_for_tensor`'s `@Tensor n a` beside it
    /// gives `n = 3` and `a = @Int`.
    fn blessed_solutions(&mut self, key: Key, t: Type, profile: &[(StrId, Solved)], scope: &Scope) -> HashMap<StrId, Raw> {
        let mut out = HashMap::new();
        let Some(&(_, AstItem::Def { sig: Some(sig), .. }, _)) = self.index.get(&key) else { return out };
        let (head, written) = self.ast().spine(*sig);
        let Some((module, name)) = self.ast().type_con(head) else { return out };
        let Some(class) = self.type_key(module, name, scope) else { return out };
        let Some(&(_, AstItem::Struct { params, fields, .. }, _)) = self.index.get(&class) else { return out };
        let [field] = self.ast().slice(*fields) else { return out };
        let field_ty = field.ty;
        let params = self.ast().slice(*params).to_vec();
        let mut by_param = Vec::new();
        self.walk_solutions(field_ty, t, &params, scope, &mut by_param, &mut Vec::new());
        let wanted: Vec<StrId> = profile.iter().filter(|(_, s)| *s == Solved::Unified).map(|(n, _)| *n).collect();
        let mut found = Vec::new();
        for (param, arg) in params.iter().zip(&written) {
            if let Some(&(_, pt)) = by_param.iter().find(|(n, _)| n == param) {
                self.walk_solutions(*arg, pt, &wanted, scope, &mut found, &mut Vec::new());
            }
        }
        for (name, t) in found {
            if let (false, Ok(r)) = (out.contains_key(&name), self.frontend_type(t, scope)) {
                out.insert(name, r);
            }
        }
        out
    }

    /// CORE's `name`, its `&` fields left to the kernel.
    fn core_value(&mut self, name: &str, scope: &Scope, span: Span) -> Out<Raw> {
        self.instance((StrId::intern(CORE), StrId::intern(name)), None, scope, span)
    }

    /// `[a, b, c]`: the `@Vec` of its elements, pushed in order onto an
    /// empty one, handed to the `@ISeqLit` instance the checker resolved,
    /// as the desugarer builds it. The empty `@Vec` is at the elements'
    /// type, which the checker found for the first element, or for the
    /// literal itself when it is the `@Vec`.
    ///
    /// Inside a computation, `bound` collects what the elements perform, as
    /// in [`Self::construct_bare`].
    pub(super) fn sequence(&mut self, e: Aol<Expr>, items: utilities::Slice<Aol<Expr>>, scope: &Scope, span: Span, mut bound: Option<&mut Vec<effects::Bound>>) -> Out<Raw> {
        let items = self.ast().slice(items).to_vec();
        let hook = self.hook(e, scope, span)?;
        let elem = match items.first() {
            Some(&first) => self.type_of(first, scope),
            None => None,
        };
        let new = app(self.core_value("@vec_new", scope, span)?, self.unit_value(span)?);
        let mut acc = match elem {
            Some(t) => {
                let vec = app(self.machine_type("@Vec", span)?, t);
                raw(RawKind::Ann(Box::new(new), Box::new(vec)), span)
            }
            None if hook.is_none() => self.annotate(e, new, scope),
            None => new,
        };
        for item in items {
            let push = self.core_value("@vec_push", scope, span)?;
            acc = app(app(push, acc), self.operand(item, scope, bound.as_deref_mut())?);
        }
        match hook {
            Some(f) => Ok(self.annotate(e, app(f, acc), scope)),
            None => Ok(acc),
        }
    }

    /// `[lo ... hi]` or `[lo ...]`: its `@IRange` or `@IRangeFrom` instance's
    /// field applied to the bounds.
    pub(super) fn range(&mut self, e: Aol<Expr>, lo: Aol<Expr>, hi: Option<Aol<Expr>>, scope: &Scope, span: Span, mut bound: Option<&mut Vec<effects::Bound>>) -> Out<Raw> {
        let f = self.hook(e, scope, span)?.ok_or("a range with no instance resolved")?;
        let applied = app(f, self.operand(lo, scope, bound.as_deref_mut())?);
        let applied = match hi {
            Some(hi) => app(applied, self.operand(hi, scope, bound)?),
            None => applied,
        };
        Ok(self.annotate(e, applied, scope))
    }

    /// `recv.[lo ... hi]`: its `@ISlice` instance's field applied to the
    /// sequence and the bounds.
    pub(super) fn slice(&mut self, e: Aol<Expr>, recv: Aol<Expr>, slots: utilities::Slice<SliceSlot>, scope: &Scope, span: Span, mut bound: Option<&mut Vec<effects::Bound>>) -> Out<Raw> {
        let Some(f) = self.hook(e, scope, span)? else { return Err("a tensor slice".into()) };
        let [SliceSlot::Range(lo, hi)] = self.ast().slice(slots) else { return Err("a tensor slice".into()) };
        let (lo, hi) = (*lo, *hi);
        let recv = self.operand(recv, scope, bound.as_deref_mut())?;
        let lo = self.operand(lo, scope, bound.as_deref_mut())?;
        let applied = app(app(app(f, recv), lo), self.operand(hi, scope, bound)?);
        Ok(self.annotate(e, applied, scope))
    }

    /// Operand `e` of a literal: its value, with what it performs appended
    /// to `bound` inside a computation.
    fn operand(&mut self, e: Aol<Expr>, scope: &Scope, bound: Option<&mut Vec<effects::Bound>>) -> Out<Raw> {
        match bound {
            Some(bound) => self.value(e, scope, bound),
            None => self.expr(e, scope),
        }
    }

    /// A reference to a definition at `site`, applied to its `&` fields: a
    /// `_` for each the kernel infers, the resolved instance for the others.
    fn global(&mut self, site: Aol<Expr>, module: Option<StrId>, name: StrId, scope: &Scope, span: Span) -> Out<Raw> {
        let resolved = self.comp.resolved;
        if resolved.deferred_sites.contains(&site) {
            return Err(format!("`{name}`, which the checker resolved only in a later round"));
        }
        // A blessed interface's name stands for its one field of the
        // instance the checker found.
        if let Some(field) = resolved.blessed_sites.get(&site) {
            let ctx = resolved.ctx_args.get(&site).ok_or_else(|| format!("`{name}` with no instance resolved"))?;
            let named = match ctx {
                CtxVal::Bare(n) if !scope.is_local(*n) => Some(self.value_key(None, None, *n, scope)?),
                CtxVal::Qualified { module, name } => Some((*module, *name)),
                _ => None,
            };
            let site_ty = self.comp.units[scope.unit].checker.expr_ty(site);
            let instance = match (named, site_ty) {
                (Some(key), Some(t)) => {
                    let kname = self.reference(key, scope)?;
                    let profile = self.profiles.get(&key).cloned().unwrap_or_default();
                    let solutions = self.blessed_solutions(key, t, &profile, scope);
                    self.with_ctx(var(&kname, span), &profile, &solutions, None, scope, span)?
                }
                _ => self.ctx_value(ctx, scope, span)?,
            };
            return Ok(raw(RawKind::Field(Box::new(instance), field.as_str().into()), span));
        }
        if let Some(op) = self.operation_use(site, module, name, scope, span)? {
            return Ok(op);
        }
        if module.is_some_and(|m| m.as_str() == TARGET) {
            return self.target_constant(site, name, scope, span);
        }
        let key = self.value_key(Some(site), module, name, scope)?;
        let kname = self.reference(key, scope)?;
        let profile = self.profiles.get(&key).cloned().unwrap_or_default();
        let ctx = resolved.ctx_args.get(&site);
        // A definition used in its own body is at its own levels.
        let head = match self.level_params.get(&key) {
            Some(levels) if key == scope.owner && !levels.is_empty() => {
                let args = levels.iter().map(|(l, _)| LevelArg { name: l.clone(), level: RawLevel::Name(l.clone(), span), span }).collect();
                raw(RawKind::Var(kname.clone(), args), span)
            }
            _ => var(&kname, span),
        };
        let unified = profile.iter().any(|(_, s)| *s == Solved::Unified);
        // The checker's type at an operator is its application's, so the
        // walk starts past the operands. See Note [Operators solved by their result].
        let operands = match self.ast().expr(site) {
            Expr::Var { .. } => Some(0),
            Expr::UnOp { .. } => Some(1),
            Expr::BinOp { .. } => Some(2),
            _ => None,
        };
        // A call of the definition itself stays bare, for the kernel to see
        // as structural recursion, unless a field is read off it.
        let solving = unified && (key != scope.owner || self.projected == Some(site)) && operands.is_some();
        let operands = operands.unwrap_or(0);
        let (solutions, record_rows) = if solving { self.solutions(key, site, operands, &profile, scope) } else { Default::default() };
        let applied = self.with_ctx(head, &profile, &solutions, ctx, scope, span)?;
        // What the walk did not reach, the checker's type for the reference
        // fixes.
        if !solving || operands > 0 {
            return Ok(applied);
        }
        // See Note [Records as nested pairs].
        if !record_rows.is_empty() {
            if let (Some(&(_, AstItem::Def { sig: Some(sig), .. }, _)), Some(t)) = (self.index.get(&key), self.comp.units[scope.unit].checker.expr_ty(site)) {
                let adapted = self.adapt_use(*sig, t, &record_rows, applied, scope, span)?;
                return Ok(self.annotate(site, adapted, scope));
            }
        }
        Ok(self.annotate(site, applied, scope))
    }

    /// The type and size fields of `key` the checker solved at `site`, read
    /// off its type for the reference against `key`'s written signature.
    /// See Note [Solutions read off the use's type].
    /// Also each record row field solved, with the names of the fields it
    /// stands for.
    /// With `operands`, `site` is an operator applied to that many, and its
    /// type is the result's.
    fn solutions(&mut self, key: Key, site: Aol<Expr>, operands: usize, profile: &[(StrId, Solved)], scope: &Scope) -> (HashMap<StrId, Raw>, HashMap<StrId, Vec<StrId>>) {
        let mut out = HashMap::new();
        let mut record_rows = HashMap::new();
        let Some(&(_, AstItem::Def { sig: Some(sig), .. } | AstItem::Alias { sig, .. }, _)) = self.index.get(&key) else { return (out, record_rows) };
        let Some(t) = self.comp.units[scope.unit].checker.expr_ty(site) else { return (out, record_rows) };
        let wanted: Vec<StrId> = profile.iter().filter(|(_, s)| *s == Solved::Unified).map(|(n, _)| *n).collect();
        let mut found: Vec<(StrId, Type)> = Vec::new();
        let mut rows: Vec<WalkedRow> = Vec::new();
        let mut written = *sig;
        for _ in 0..operands {
            match self.ast().expr(written) {
                Expr::Arrow { to, .. } => written = *to,
                _ => return (out, record_rows),
            }
        }
        self.walk_solutions(written, t, &wanted, scope, &mut found, &mut rows);
        // See Note [Fields only an instance fixes].
        let checker = self.comp.units[scope.unit].checker;
        if let Some(req) = checker.ctx_req(site).filter(|_| wanted.iter().any(|w| !found.iter().any(|(n, _)| n == w))) {
            let instances: Vec<Aol<Expr>> = self.ast().ctx_params.get(*sig).map_or_else(Vec::new, |f| {
                self.ast().slice(*f).iter().filter(|f| profile.iter().any(|(n, s)| *n == f.name && *s == Solved::Instance)).map(|f| f.ty).collect()
            });
            let parts = match (instances.len(), checker.types().node(req)) {
                (1, _) => vec![req],
                (_, TypeNode::Tuple(items)) => checker.types().items(items),
                _ => Vec::new(),
            };
            if parts.len() == instances.len() {
                for (field, part) in instances.into_iter().zip(parts) {
                    self.walk_solutions(field, part, &wanted, scope, &mut found, &mut Vec::new());
                }
            }
        }
        for (name, t) in found {
            if let (false, Ok(r)) = (out.contains_key(&name), self.frontend_type(t, scope)) {
                out.insert(name, r);
            }
        }
        // See Note [Effect arguments left to inference].
        if let Some(h) = self.hidden.get(&key).cloned().filter(|_| operands == 0) {
            let mut args = Vec::new();
            self.walk_hidden(&h, h.ty, t, scope, &mut args);
            for (name, t) in args {
                if let (false, Ok(r)) = (out.contains_key(&name), self.frontend_type(t, scope)) {
                    out.insert(name, r);
                }
            }
        }
        // See Note [Label variables read off rows].
        let fields = self.ast().ctx_params.get(*sig).map_or_else(Vec::new, |f| self.ast().slice(*f).to_vec());
        let unit = self.index.get(&key).map_or(scope.unit, |d| d.0);
        let label_fields: Vec<StrId> = fields
            .iter()
            .filter(|f| wanted.contains(&f.name) && self.comp.units[unit].checker.field_sort(f.ty) == Some("@Effect"))
            .map(|f| f.name)
            .collect();
        let is_label = |n: &StrId| label_fields.contains(n);
        let types = self.comp.units[scope.unit].checker.types();
        let mut labels: HashMap<StrId, (StrId, Type)> = HashMap::new();
        loop {
            let mut progress = false;
            for (entries, tail, eff) in rows.iter().filter_map(|r| match r {
                WalkedRow::Effect(e, t, eff) => Some((e, t, eff)),
                WalkedRow::Record(..) => None,
            }) {
                let (vars, named): (Vec<StrId>, Vec<StrId>) = entries.iter().chain(tail.iter().filter(|t| is_label(t))).partition(|n| is_label(n));
                let open = tail.is_some_and(|t| !is_label(&t));
                let unsolved: Vec<StrId> = vars.iter().copied().filter(|v| !labels.contains_key(v)).collect();
                let [v] = unsolved[..] else { continue };
                let mut drop: Vec<StrId> = named.clone();
                drop.extend(vars.iter().filter_map(|v| labels.get(v).map(|l| l.0)));
                let left = row_labels(types, *eff, &drop);
                if let ([(l, args)], false, None) = (&left[..], open, row_tail(types, *eff)) {
                    labels.insert(v, (*l, *args));
                    progress = true;
                }
            }
            if !progress {
                break;
            }
        }
        for (v, (l, args)) in &labels {
            let Ok((_, mut term)) = self.label(*l, scope, Span::at(0)) else { continue };
            let args = match types.node(*args) {
                TypeNode::Tuple(items) if self.effect_arity(*l, scope) > 0 => types.items(items),
                _ => Vec::new(),
            };
            let args: Out<Vec<Raw>> = args.into_iter().map(|a| self.frontend_type(a, scope)).collect();
            let Ok(args) = args else { continue };
            term = args.into_iter().fold(term, app);
            out.entry(*v).or_insert(term);
        }
        let mut effect_rows = Vec::new();
        for r in rows {
            match r {
                WalkedRow::Effect(e, t, eff) => effect_rows.push((e, t, eff)),
                WalkedRow::Record(written, tail, row) => {
                    if out.contains_key(&tail) {
                        continue;
                    }
                    if let Ok((r, labels)) = self.record_row_without(row, &written, scope) {
                        out.insert(tail, r);
                        record_rows.insert(tail, labels);
                    }
                }
            }
        }
        for (entries, tail, eff) in effect_rows {
            let Some(tail) = tail.filter(|t| wanted.contains(t) && !is_label(t)) else { continue };
            let mut drop: Vec<StrId> = Vec::new();
            for n in &entries {
                match labels.get(n) {
                    Some((l, _)) => drop.push(*l),
                    None if is_label(n) => {
                        drop.clear();
                        break;
                    }
                    None => drop.push(*n),
                }
            }
            if drop.len() != entries.len() {
                continue;
            }
            if let (false, Ok(r)) = (out.contains_key(&tail), self.frontend_row_without(eff, &drop, scope)) {
                out.insert(tail, r);
            }
        }
        (out, record_rows)
    }

    /// Walk the checker's type `own` for a definition beside its type `t` at
    /// a use, recording what each binder of `h` stands for there.
    fn walk_hidden(&self, h: &Hidden, own: Type, t: Type, scope: &Scope, found: &mut Vec<(StrId, Type)>) {
        let theirs = self.comp.units[h.unit].checker.types();
        let ours = self.comp.units[scope.unit].checker.types();
        match (theirs.node(own), ours.node(t)) {
            (TypeNode::Var(v), _) => {
                if let Some((name, ..)) = h.vars.iter().find(|(_, w, _)| *w == v) {
                    found.push((*name, t));
                }
            }
            (TypeNode::Arrow(a, b, e), TypeNode::Arrow(x, y, f)) => {
                self.walk_hidden(h, a, x, scope, found);
                self.walk_hidden(h, b, y, scope, found);
                self.walk_hidden(h, e, f, scope, found);
            }
            (TypeNode::App(f, a), TypeNode::App(g, b)) => {
                self.walk_hidden(h, f, g, scope, found);
                self.walk_hidden(h, a, b, scope, found);
            }
            (TypeNode::Tuple(xs), TypeNode::Tuple(ys)) => {
                let (xs, ys) = (theirs.items(xs), ours.items(ys));
                if xs.len() == ys.len() {
                    for (x, y) in xs.into_iter().zip(ys) {
                        self.walk_hidden(h, x, y, scope, found);
                    }
                }
            }
            (TypeNode::Record(a), TypeNode::Record(b)) => self.walk_hidden(h, a, b, scope, found),
            (TypeNode::RowField(l, a, r), _) => {
                let mut cur = t;
                while let TypeNode::RowField(m, b, rest) = ours.node(cur) {
                    if m == l {
                        self.walk_hidden(h, a, b, scope, found);
                        break;
                    }
                    cur = rest;
                }
                if !matches!(theirs.node(r), TypeNode::Var(_)) {
                    self.walk_hidden(h, r, t, scope, found);
                }
            }
            // Rows are unordered: an entry pairs with the use's entry of
            // the same effect. A row variable in the tail is not an
            // argument.
            (TypeNode::RowExtend(label, args, rest), _) => {
                if let TypeNode::Con(name) = theirs.node(label) {
                    let mut cur = t;
                    while let TypeNode::RowExtend(l, b, more) = ours.node(cur) {
                        if matches!(ours.node(l), TypeNode::Con(n) if n == name) {
                            self.walk_hidden(h, args, b, scope, found);
                            break;
                        }
                        cur = more;
                    }
                }
                if !matches!(theirs.node(rest), TypeNode::Var(_)) {
                    self.walk_hidden(h, rest, t, scope, found);
                }
            }
            _ => {}
        }
    }

    /// Walk written type `ty` beside the checker's `t`, recording what each
    /// field of `wanted` stands for, and each row tail with the labels the
    /// written row names ahead of it.
    fn walk_solutions(&self, ty: Aol<Expr>, t: Type, wanted: &[StrId], scope: &Scope, found: &mut Vec<(StrId, Type)>, rows: &mut Vec<WalkedRow>) {
        let types = self.comp.units[scope.unit].checker.types();
        // A type-level definition: the checker's type holds it glued to its
        // unfolding, so its arguments pair with the written ones only when
        // the written head names it too.
        if let Expr::App(..) = self.ast().expr(ty) {
            let (head, written) = self.ast().spine(ty);
            let head_name = self.ast().type_con(head).map(|(_, name)| name);
            if let TypeNode::Alias(name, args, _) = types.node_raw(t) {
                let args = types.items(args);
                if head_name == Some(name) && args.len() == written.len() {
                    for (w, a) in written.into_iter().zip(args) {
                        self.walk_solutions(w, a, wanted, scope, found, rows);
                    }
                }
                return;
            }
            let defined = head_name
                .and_then(|n| self.type_key(None, n, scope))
                .is_some_and(|k| matches!(self.index.get(&k), Some((_, AstItem::Def { .. } | AstItem::Alias { .. }, _))));
            if defined {
                return;
            }
        }
        match (self.ast().expr(ty), types.node(t)) {
            (Expr::Var { module: None, name }, _) if wanted.contains(name) => found.push((*name, t)),
            (Expr::App(f, a), TypeNode::App(g, b)) if !self.ast().lambda_headed(ty) => {
                self.walk_solutions(*f, g, wanted, scope, found, rows);
                self.walk_solutions(*a, b, wanted, scope, found, rows);
            }
            (Expr::Arrow { from, effect, to, .. }, TypeNode::Arrow(a, b, eff)) => {
                self.walk_solutions(*from, a, wanted, scope, found, rows);
                self.walk_solutions(*to, b, wanted, scope, found, rows);
                if let Some(row) = effect {
                    // An effect's arguments, written beside the checker's for
                    // the same effect.
                    for entry in self.ast().slice(row.entries) {
                        let Some((_, args)) = row_labels(types, eff, &[]).into_iter().find(|(n, _)| *n == entry.name) else { continue };
                        let args = match types.node(args) {
                            TypeNode::Tuple(items) => types.items(items),
                            TypeNode::RowEmpty => Vec::new(),
                            _ => vec![args],
                        };
                        let written = self.ast().slice(entry.args);
                        if written.len() == args.len() {
                            for (w, a) in written.iter().zip(args) {
                                self.walk_solutions(*w, a, wanted, scope, found, rows);
                            }
                        }
                    }
                    let named = self.ast().slice(row.entries).iter().map(|e| e.name).collect();
                    rows.push(WalkedRow::Effect(named, row.tail, eff));
                }
            }
            (Expr::RecordType { fields, tail }, TypeNode::Record(row)) => {
                let (entries, _) = records::row_entries(types, row);
                let mut used = vec![false; entries.len()];
                let fields = self.ast().slice(*fields).to_vec();
                for f in &fields {
                    let Some(i) = (0..entries.len()).find(|i| !used[*i] && entries[*i].0 == f.name) else { continue };
                    used[i] = true;
                    self.walk_solutions(f.ty, entries[i].1, wanted, scope, found, rows);
                }
                if let Some(tail) = tail.filter(|t| wanted.contains(t)) {
                    rows.push(WalkedRow::Record(fields.iter().map(|f| f.name).collect(), tail, row));
                }
            }
            (Expr::Tuple(items), TypeNode::Tuple(ts)) => {
                let ts = types.items(ts);
                for (i, t) in self.ast().slice(*items).iter().zip(ts) {
                    self.walk_solutions(*i, t, wanted, scope, found, rows);
                }
            }
            _ => {}
        }
    }

    /// `raw`, which elaborates expression `e`, ascribed the type the checker
    /// inferred for `e` when the kernel can state it.
    fn annotate(&mut self, e: Aol<Expr>, raw_term: Raw, scope: &Scope) -> Raw {
        match self.type_of(e, scope) {
            Some(ty) => {
                let span = raw_term.span;
                raw(RawKind::Ann(Box::new(raw_term), Box::new(ty)), span)
            }
            None => raw_term,
        }
    }

    /// Whether operator `op` at `site` is one the checker folded itself, in a
    /// type, where it resolves no instance: the prelude's, on sizes and
    /// booleans (Frontend-Bool-Conversion).
    fn folded_operator(&self, site: Aol<Expr>, op: StrId) -> bool {
        let resolved = self.comp.resolved;
        !resolved.ctx_args.contains_key(&site)
            && !resolved.call_modules.contains_key(&site)
            && PRELUDE_OPERATORS.contains(&op.as_str())
    }

    /// `@refl a`, `@transp t B u t2 e` and `@cast A B e x` at `site`, the
    /// kernel's primitives, and the integer cast `@cast x`, a postulate from
    /// the checker's type for `x` to the one it casts to.
    fn primitive(&mut self, site: Aol<Expr>, head: Aol<Expr>, args: &[Aol<Expr>], scope: &Scope, span: Span) -> Out<Option<Raw>> {
        let Expr::Var { module: None, name } = self.ast().expr(head) else { return Ok(None) };
        if scope.is_local(*name) {
            return Ok(None);
        }
        let prim = match (name.as_str(), args.len()) {
            ("@refl", 1) => Primitive::Refl,
            ("@transp", 5) => Primitive::Transp,
            ("@cast", 4) => Primitive::Cast,
            ("@cast", 1) => {
                let cast = self.int_cast(site, head, args[0], scope, span)?;
                return Ok(Some(app(cast, self.expr(args[0], scope)?)));
            }
            _ => return Ok(None),
        };
        let args = args.iter().map(|a| self.expr(*a, scope)).collect::<Out<Vec<_>>>()?;
        Ok(Some(raw(RawKind::Prim(prim, args), span)))
    }

    /// Whether `head` applied to `args` is the integer cast `@cast x`.
    fn is_int_cast(&self, head: Aol<Expr>, args: &[Aol<Expr>], scope: &Scope) -> bool {
        args.len() == 1 && matches!(self.ast().expr(head), Expr::Var { module: None, name } if name.as_str() == "@cast" && !scope.is_local(*name))
    }

    /// The integer cast `@cast` at `site`, of `operand`: a postulate from the
    /// checker's type for the operand to the one it casts to.
    fn int_cast(&mut self, site: Aol<Expr>, head: Aol<Expr>, operand: Aol<Expr>, scope: &Scope, span: Span) -> Out<Raw> {
        // A cast checked against its target records no type at its head,
        // only at its operand and at itself.
        let checker = self.comp.units[scope.unit].checker;
        let (from, to) = match checker.expr_ty(head).map(|t| checker.types().node(t)) {
            Some(TypeNode::Arrow(from, to, _)) => (from, to),
            _ => (
                checker.expr_ty(operand).ok_or("an integer cast whose operand the checker did not type")?,
                checker.expr_ty(site).ok_or("an integer cast the checker did not type")?,
            ),
        };
        if let TypeNode::Var(_) = checker.types().node(from) {
            return Err("an integer cast of an operand whose type the checker left open".into());
        }
        let ty = raw(RawKind::Pi("_".into(), Box::new(self.frontend_type(from, scope)?), Box::new(self.frontend_type(to, scope)?)), span);
        self.postulate(&format!("@cast {} -> {}", checker.show(from), checker.show(to)), ty, span)
    }

    /// The machine type the checker gave literal `e`, unless it is the
    /// kernel's `@Nat` or `@Int`, whose numerals compute.
    fn machine_literal_type(&self, e: Aol<Expr>, scope: &Scope) -> Option<&'static str> {
        let checker = self.comp.units[scope.unit].checker;
        let TypeNode::Con(name) = checker.types().node(checker.expr_ty(e)?) else { return None };
        MACHINE_TYPES.iter().map(|(n, _)| *n).find(|n| *n == name.as_str())
    }

    /// Whether the checker typed literal `e` `@Int`.
    fn literal_is_int(&self, e: Aol<Expr>, scope: &Scope) -> bool {
        let checker = self.comp.units[scope.unit].checker;
        checker.expr_ty(e).is_some_and(|t| matches!(checker.types().node(t), TypeNode::Con(n) if n.as_str() == "@Int"))
    }

    /// Whether the checker found `e` to be a type.
    fn is_type_term(&self, e: Aol<Expr>, scope: &Scope) -> bool {
        let checker = self.comp.units[scope.unit].checker;
        let Some(t) = checker.expr_ty(e) else { return false };
        let types = checker.types();
        matches!(types.node(t), TypeNode::App(f, _) if matches!(types.node(f), TypeNode::Con(n) if n.as_str() == "@Type"))
    }

    /// The type the checker inferred for `e`, as a kernel type.
    fn type_of(&mut self, e: Aol<Expr>, scope: &Scope) -> Option<Raw> {
        if scope.refined {
            return None;
        }
        let t = self.comp.units[scope.unit].checker.expr_ty(e)?;
        self.frontend_type(t, scope).ok()
    }

    /// The domains of the function type the checker inferred for `e`, the
    /// first `n` of them.
    fn domains(&self, e: Aol<Expr>, n: usize, scope: &Scope) -> impl Iterator<Item = Option<Type>> {
        let checker = self.comp.units[scope.unit].checker;
        let checker = checker.expr_ty(e).map(|t| (checker, t));
        let mut out = Vec::new();
        if let Some((checker, mut t)) = checker {
            for _ in 0..n {
                match checker.types().node(t) {
                    TypeNode::Arrow(dom, cod, _) => {
                        out.push(Some(dom));
                        t = cod;
                    }
                    _ => break,
                }
            }
        }
        out.resize(n, None);
        out.into_iter()
    }

    /// A type of the checker's, read in `scope`: its variables are the
    /// signature's, by name.
    fn frontend_type(&mut self, t: Type, scope: &Scope) -> Out<Raw> {
        let span = Span::at(0);
        let types = self.comp.units[scope.unit].checker.types();
        match types.node(t) {
            TypeNode::Var(id) => match scope.vars.get(&id) {
                Some(name) if scope.is_local(StrId::intern(name)) => Ok(var(name, span)),
                // See Note [Types nothing fixes].
                _ if self.closing => self.closed_default(id, scope, span),
                _ => Err(LEFT_OPEN.into()),
            },
            TypeNode::Con(name) if name.as_str() == "{}" => self.unit_type(span),
            // The checker's spine for `@Tensor n a`.
            TypeNode::Con(name) if name.as_str() == "@tensor" => self.machine_type("@Tensor", span),
            // See Note [A clause's own types].
            TypeNode::Con(name) if name.as_str().starts_with('`') && scope.is_local(name) => Ok(var(scope.local(name).expect("a local"), span)),
            TypeNode::Con(name) => self.type_name(None, name, scope, span),
            TypeNode::Nat(n) => Ok(raw(RawKind::Nat(n), span)),
            TypeNode::NatAdd(a, b) => Ok(raw(RawKind::Operator("+".into(), vec![self.frontend_type(a, scope)?, self.frontend_type(b, scope)?]), span)),
            TypeNode::NatMul(a, b) => Ok(raw(RawKind::Operator("*".into(), vec![self.frontend_type(a, scope)?, self.frontend_type(b, scope)?]), span)),
            TypeNode::App(f, a) => {
                if types.universe_level(t).is_some() {
                    let level = self.frontend_level(a, scope).ok_or("a universe at a level variable the definition does not generalise (#538)")?;
                    return Ok(raw(RawKind::Sort(level), span));
                }
                let f = self.frontend_type(f, scope)?;
                let a = self.frontend_type(a, scope)?;
                Ok(app(f, a))
            }
            TypeNode::Arrow(a, b, eff) => {
                let dom = self.frontend_type(a, scope)?;
                let mut cod = self.frontend_type(b, scope)?;
                if !matches!(types.node(eff), TypeNode::RowEmpty) {
                    let row = self.frontend_row(eff, scope)?;
                    cod = self.computation(row, cod, span)?;
                }
                Ok(raw(RawKind::Pi("_".into(), Box::new(dom), Box::new(cod)), span))
            }
            TypeNode::RowEmpty | TypeNode::RowExtend(..) => self.frontend_row(t, scope),
            TypeNode::Record(row) => {
                let shape = self.checker_record(row, scope)?;
                self.record_type(&shape, span)
            }
            TypeNode::Tuple(items) => {
                let items = types.items(items);
                let end = self.unit_type(span)?;
                let items: Vec<Raw> = items.into_iter().map(|t| self.frontend_type(t, scope)).collect::<Out<_>>()?;
                Ok(items.into_iter().rev().fold(end, |acc, t| raw(RawKind::Sigma("_".into(), Box::new(t), Box::new(acc)), span)))
            }
            _ => Err("a type the kernel cannot state yet".into()),
        }
    }

    /// The closed type the elaboration puts for checker variable `id`, which
    /// nothing in the definition fixes: `0` for a size, and for a type the
    /// least one at its level, `@Unit` at level 1 and `@Type n` at `n + 1`.
    /// See Note [Types nothing fixes].
    fn closed_default(&mut self, id: VarId, scope: &Scope, span: Span) -> Out<Raw> {
        let checker = self.comp.units[scope.unit].checker;
        if checker.is_size_var(id) {
            return Ok(raw(RawKind::Nat(0), span));
        }
        let level = checker.var_level(id).and_then(|l| match checker.types().node(l) {
            TypeNode::Nat(n) => Some(n),
            _ => None,
        });
        match level {
            Some(n) if n > 1 => Ok(sort(u32::try_from(n - 1).map_err(|_| "a universe too large")?, span)),
            _ => self.unit_type(span),
        }
    }

    /// `head` applied to its `&` fields, by `profile`, the instances from `ctx`.
    fn with_ctx(
        &mut self,
        head: Raw,
        profile: &[(StrId, Solved)],
        solutions: &HashMap<StrId, Raw>,
        ctx: Option<&CtxVal>,
        scope: &Scope,
        span: Span,
    ) -> Out<Raw> {
        let instances = profile.iter().filter(|(_, s)| *s != Solved::Unified).count();
        let parts: Vec<&CtxVal> = match (instances, ctx) {
            (0, _) => Vec::new(),
            (_, None) => return Err("an instance the checker left unresolved".into()),
            (1, Some(v)) => vec![v],
            (_, Some(CtxVal::Tuple(parts))) if parts.len() == instances => parts.iter().collect(),
            (_, Some(_)) => return Err("a bundle of instances in an unexpected shape".into()),
        };
        let mut parts = parts.into_iter();
        let mut acc = head;
        for (name, s) in profile {
            let arg = match s {
                Solved::Unified => solutions.get(name).cloned().unwrap_or_else(|| hole(span)),
                Solved::Instance => self.ctx_value(parts.next().expect("one value per instance"), scope, span)?,
                Solved::Proof => return Err("a proof of a `&` proposition, which the frontend decides (#540)".into()),
            };
            acc = app(acc, arg);
        }
        Ok(acc)
    }

    /// The definition a value name at `site` refers to.
    fn value_key(&self, site: Option<Aol<Expr>>, module: Option<StrId>, name: StrId, scope: &Scope) -> Out<Key> {
        let homes = &self.homes[scope.unit];
        let module = match module {
            Some(q) => homes.modules.get(&q).copied().unwrap_or(q),
            None => match site.and_then(|s| self.comp.resolved.call_modules.get(&s)).or_else(|| homes.values.get(&name)) {
                Some(m) => *m,
                None if name.as_str().starts_with('@') => StrId::intern(CORE),
                None if self.index.contains_key(&(self.comp.units[scope.unit].checker.module_name(), name)) => {
                    self.comp.units[scope.unit].checker.module_name()
                }
                None => return Err(format!("`{name}`, which no module in scope defines")),
            },
        };
        Ok((module, name))
    }

    /// A resolved instance as a term.
    fn ctx_value(&mut self, v: &CtxVal, scope: &Scope, span: Span) -> Out<Raw> {
        match v {
            CtxVal::Bare(name) if scope.is_local(*name) => Ok(var(scope.local(*name).expect("a local"), span)),
            CtxVal::Bare(name) => {
                let key = self.value_key(None, None, *name, scope)?;
                self.instance(key, None, scope, span)
            }
            CtxVal::Qualified { module, name } => self.instance((*module, *name), None, scope, span),
            CtxVal::App(f, x) => {
                let key = match &**f {
                    CtxVal::Bare(name) => self.value_key(None, None, *name, scope)?,
                    CtxVal::Qualified { module, name } => (*module, *name),
                    _ => return Err("an instance applied in an unexpected shape".into()),
                };
                self.instance(key, Some(x), scope, span)
            }
            CtxVal::Expr(e) => self.expr(*e, scope),
            CtxVal::Tuple(_) | CtxVal::Proj(..) => Err("a bundle of instances".into()),
            CtxVal::Nat(_) => Err("a size passed at run time".into()),
            CtxVal::Proof => Err("a proof of a `&` proposition, which the frontend decides (#540)".into()),
        }
    }

    /// Instance `key`, applied to its own `&` fields, the instances among
    /// them from `own`.
    fn instance(&mut self, key: Key, own: Option<&CtxVal>, scope: &Scope, span: Span) -> Out<Raw> {
        let kname = self.reference(key, scope)?;
        let profile = self.profiles.get(&key).cloned().unwrap_or_default();
        self.with_ctx(var(&kname, span), &profile, &HashMap::new(), own, scope, span)
    }

    /// `f x` written with a pipe; `x |> \ | arms` is a match on `x`.
    fn apply(&mut self, f: Aol<Expr>, x: Aol<Expr>, scope: &Scope, span: Span) -> Out<Raw> {
        if let Some(arms) = self.match_lambda(f) {
            let scrut = self.expr(x, scope)?;
            return self.matching(vec![scrut], arms, Some(f), scope, span);
        }
        let dom = self.domains(f, 1, scope).next().flatten();
        let head = self.expr(f, scope)?;
        let v = self.expr(x, scope)?;
        Ok(app(head, self.argument(v, x, dom, scope)?))
    }

    /// Argument `a`, elaborated as `v`, where the checker's `dom` is
    /// expected: a struct where a record is expected is the record of its
    /// fields. See Note [Records as nested pairs].
    fn argument(&mut self, v: Raw, a: Aol<Expr>, dom: Option<Type>, scope: &Scope) -> Out<Raw> {
        if self.comp.resolved.promotions.contains_key(&a) {
            return Ok(v);
        }
        let (Some(dom), Some(found)) = (dom, self.comp.units[scope.unit].checker.expr_ty(a)) else { return Ok(v) };
        let span = self.expr_span(a);
        self.struct_as_record(&v, found, dom, scope, span).unwrap_or(Ok(v))
    }

    /// The arms of `\ | arms`: a lambda whose body matches its one parameter.
    fn match_lambda(&self, f: Aol<Expr>) -> Option<utilities::Slice<Arm>> {
        let Expr::Lambda { params, body } = self.ast().expr(f) else { return None };
        let [param] = self.ast().slice(*params) else { return None };
        let (Pattern::Var(arg), Expr::Match { scrut, arms, .. }) = (self.ast().pat(param.pat), self.ast().expr(*body)) else {
            return None;
        };
        let matches_param = matches!(self.ast().expr(*scrut), Expr::Var { module: None, name } if name == arg);
        matches_param.then_some(*arms)
    }

    /// The values a lambda's body `scrut` matches: its parameters, in order.
    fn matched_params(&self, scrut: Aol<Expr>, params: &[LamParam]) -> Out<Vec<Aol<Expr>>> {
        let items = match self.ast().expr(scrut) {
            Expr::Tuple(items) if params.len() > 1 => self.ast().slice(*items).to_vec(),
            _ => vec![scrut],
        };
        let is_param = |(x, p): (&Aol<Expr>, &LamParam)| {
            matches!((self.ast().pat(p.pat), self.ast().expr(*x)), (Pattern::Var(a), Expr::Var { module: None, name }) if a == name)
        };
        if items.len() != params.len() || !items.iter().zip(params).all(is_param) {
            return Err("a match on a value other than the lambda's parameters".into());
        }
        Ok(items)
    }

    fn arms(&mut self, arms: utilities::Slice<Arm>, scope: &Scope) -> Out<Vec<RawArm>> {
        let arms = self.ast().slice(arms).to_vec();
        arms.iter().map(|arm| self.arm(arm, scope)).collect()
    }

    fn arm(&mut self, arm: &Arm, scope: &Scope) -> Out<RawArm> {
        if arm.guard.is_some() {
            return Err("a match arm with a guard".into());
        }
        let [pat] = self.ast().slice(arm.patterns) else {
            return Err("a match arm with several patterns".into());
        };
        let at = self.ast().pat_span(*pat).unwrap_or(Span::at(0));
        let mut refines = false;
        let mut inner = scope.clone();
        let pattern = match self.ast().pat(*pat) {
            Pattern::Wild => RawPattern::Any(None),
            Pattern::Var(x) => RawPattern::Any(Some(inner.bind(*x))),
            Pattern::Variant { module, ty: Some(ty), tag, fields } => {
                let key = self.type_key(*module, *ty, scope).ok_or_else(|| format!("the type `{ty}`, which no module in scope declares"))?;
                self.reference(key, scope)?;
                let data = self.data.get(&key).ok_or_else(|| format!("`{ty}` is not a declared type"))?;
                let (_, ctx_count, payload) = data
                    .variants
                    .iter()
                    .find(|(t, ..)| t == tag)
                    .cloned()
                    .ok_or_else(|| format!("`{ty}` has no constructor `{tag}`"))?;
                let (data_name, indexed) = (data.name.clone(), data.indexed);
                let mut binders: Vec<Option<StrId>> = vec![None; ctx_count + payload.len()];
                for (i, f) in self.ast().slice(*fields).iter().enumerate() {
                    let (slot, pat) = match f {
                        FieldPat::Positional(p) => (ctx_count + i, *p),
                        FieldPat::Named { name, pat } => (ctx_count + payload.iter().position(|n| *n == Some(*name)).ok_or("a field the constructor lacks")?, *pat),
                        FieldPat::Shorthand(name) => {
                            let slot = ctx_count + payload.iter().position(|n| *n == Some(*name)).ok_or("a field the constructor lacks")?;
                            binders[slot] = Some(*name);
                            continue;
                        }
                    };
                    if slot >= binders.len() {
                        return Err("more fields than the constructor has".into());
                    }
                    binders[slot] = match self.ast().pat(pat) {
                        Pattern::Var(x) => Some(*x),
                        Pattern::Wild => None,
                        _ => return Err("a nested pattern".into()),
                    };
                }
                let fields = binders.iter().map(|b| (None, b.map_or("_".into(), |b| inner.bind(b)))).collect();
                refines |= indexed;
                RawPattern::Ctor { data: Some(data_name), tag: tag.as_str().into(), fields }
            }
            Pattern::Variant { ty: None, .. } => return Err("a constructor pattern whose type is left to the context".into()),
            _ => return Err("a pattern the kernel's match does not take apart".into()),
        };
        inner.refined |= refines;
        let body = self.term(arm.body, &inner)?;
        let end = body.span.end;
        Ok(RawArm { pattern, body, span: Span::new(at.start, end.max(at.start)) })
    }

    /// `D.Tag.{ fields }`: the constructor with its `&` fields left to the
    /// kernel and its payload in order.
    fn construct(&mut self, site: Aol<Expr>, key: Key, tag: StrId, fields: &[FieldInit], scope: &Scope, span: Span) -> Out<Raw> {
        let built = self.construct_bare(key, tag, fields, scope, span, None)?;
        Ok(self.annotate(site, built, scope))
    }

    /// With `bound`, in a computation: the fields' values, the computations
    /// they need appended to `bound`.
    fn construct_bare(&mut self, key: Key, tag: StrId, fields: &[FieldInit], scope: &Scope, span: Span, mut bound: Option<&mut Vec<effects::Bound>>) -> Out<Raw> {
        let data = self.data.get(&key).ok_or_else(|| format!("`{}` is not a declared type", key.1))?;
        let (_, ctx_count, payload) =
            data.variants.iter().find(|(t, ..)| *t == tag).cloned().ok_or_else(|| format!("`{}` has no constructor `{tag}`", key.1))?;
        let data_name = data.name.clone();
        let mut slots: Vec<Option<Raw>> = vec![None; payload.len()];
        for (i, f) in fields.iter().enumerate() {
            let (slot, value) = match f {
                FieldInit::Positional(v) => (i, *v),
                FieldInit::Named { name, value } => (payload.iter().position(|n| *n == Some(*name)).ok_or("a field the constructor lacks")?, *value),
            };
            if slot >= slots.len() {
                return Err("more fields than the constructor has".into());
            }
            slots[slot] = Some(match bound.as_deref_mut() {
                Some(bound) => self.value(value, scope, bound)?,
                None => self.expr(value, scope)?,
            });
        }
        let mut given: Vec<(Option<Name>, Raw)> = (0..ctx_count).map(|_| (None, hole(span))).collect();
        for s in slots {
            given.push((None, s.ok_or("a constructor with a field left out")?));
        }
        Ok(raw(RawKind::Ctor { data: Some(data_name), tag: tag.as_str().into(), fields: given }, span))
    }

    fn binder(&self, pat: Aol<Pattern>) -> Out<StrId> {
        match self.ast().pat(pat) {
            Pattern::Var(name) => Ok(*name),
            Pattern::Wild => Ok(StrId::intern("_")),
            _ => Err("a binder that takes its value apart".into()),
        }
    }

    fn lambda(&mut self, site: Aol<Expr>, params: &[LamParam], body: Aol<Expr>, scope: &Scope, span: Span) -> Out<Raw> {
        let mut names = Vec::new();
        let mut anns = Vec::new();
        let mut inner = scope.clone();
        // The domains the checker inferred, for the parameters written bare.
        let mut domains = self.domains(site, params.len(), scope);
        // The parameters that take their value apart, each bound to a fresh
        // name first.
        let mut apart: Vec<(Name, Aol<Pattern>)> = Vec::new();
        for p in params {
            let inferred = domains.next().flatten();
            let ann = match p.sig {
                Some(t) if !self.written_hole(t) => Some(Box::new(self.type_expr(t, &inner)?)),
                _ => inferred.and_then(|t| self.frontend_type(t, &inner).ok()).map(Box::new),
            };
            match self.binder(p.pat) {
                Ok(name) => {
                    let kernel = inner.bind(name);
                    if let Some(t) = &ann {
                        inner.typed(&kernel, t);
                    }
                    names.push(kernel);
                }
                Err(_) => {
                    let name = self.fresh();
                    apart.push((name.clone(), p.pat));
                    names.push(name);
                }
            }
            anns.push(ann);
        }
        // See Note [Effectful code as computations].
        let rows = self.arrow_rows(site, params.len(), &inner)?;
        inner.row = rows.last().and_then(|(r, _)| (!r.is_empty()).then(|| std::rc::Rc::new(r.clone())));
        // See Note [Rows bound once].
        let framed = inner.row.is_some();
        if framed {
            let known = inner.locals.iter().map(|(_, k)| k.clone()).collect();
            self.row_frames.push(RowFrame { known, rows: Vec::new() });
        }
        let body = self.lambda_body_shared(body, params, apart, &inner, span);
        let bound = if framed { self.row_frames.pop().expect("pushed above").rows } else { Vec::new() };
        let body = bound.into_iter().rev().try_fold(body?, |b, (row, name)| -> Out<Raw> {
            Ok(raw(RawKind::Let(name, Some(Box::new(var(ROW, span))), Box::new(row), Box::new(b)), span))
        })?;
        let mut b = body;
        for (j, (n, ann)) in names.into_iter().zip(anns).enumerate().rev() {
            b = raw(RawKind::Lam(n, ann, Box::new(b)), span);
            // An arrow before the last that performs effects returns the
            // rest of the lambda as a computation.
            if let Some((row, cod)) = j.checked_sub(1).and_then(|i| rows.get(i)).filter(|(r, _)| !r.is_empty()) {
                let cod = self.frontend_type(*cod, &inner)?;
                b = self.pure_in(row, cod, b, span)?;
            }
        }
        Ok(b)
    }

    /// The body of a lambda with parameters `params`, those in `apart` taken
    /// apart, in scope `inner`.
    fn lambda_body_shared(&mut self, body: Aol<Expr>, params: &[LamParam], apart: Vec<(Name, Aol<Pattern>)>, inner: &Scope, span: Span) -> Out<Raw> {
        let inner = inner.clone();
        Ok(match (self.ast().expr(body), params) {
            (Expr::Match { scrut, arms, arity }, _) if *arity as usize == params.len() => {
                let scruts = self.matched_params(*scrut, params)?;
                let scruts = scruts.into_iter().map(|x| self.expr(x, &inner)).collect::<Out<Vec<_>>>()?;
                self.matching(scruts, *arms, None, &inner, span)?
            }
            (Expr::Match { .. }, _) => return Err("a match on other values than the lambda's parameters".into()),
            _ if !apart.is_empty() => {
                let (occs, pats): (Vec<Raw>, Vec<Aol<Pattern>>) = apart.into_iter().map(|(n, p)| (var(&n, span), p)).unzip();
                self.destructure(occs, pats, body, &inner, span)?
            }
            _ => self.term(body, &inner)?,
        })
    }
}

/// A row met walking a written signature beside the checker's type.
enum WalkedRow {
    /// An effect row: the labels written, the tail written, and the
    /// checker's row.
    Effect(Vec<StrId>, Option<StrId>, Type),
    /// A record's row: the fields written, the row variable written, and
    /// the checker's record row.
    Record(Vec<StrId>, StrId, Type),
}

// Note [Label variables read off rows]
//
// A variable `l: @Effect` of the callee's stands for one label (#585), and
// the checker's type for the use has that label where the signature says
// `l`. Rows are unordered, so the walk cannot pair them by position: a row
// the signature writes with exactly one label variable not yet solved and
// no row tail, `<A, l>`, decides it as the one label of the checker's row
// that the others do not account for. Solving one variable may decide
// another row, so this repeats. A row tail `e` is then the checker's row
// without the labels written ahead of it, the label variables' solutions
// included; a tail behind a label variable left unsolved is left to the
// kernel.

/// The labels of row `t`, each with its arguments, without one of each name
/// in `drop`.
fn row_labels(types: &frontend::Types, mut t: Type, drop: &[StrId]) -> Vec<(StrId, Type)> {
    let mut drop = drop.to_vec();
    let mut out = Vec::new();
    while let TypeNode::RowExtend(label, args, rest) = types.node(t) {
        if let TypeNode::Con(name) = types.node(label) {
            match drop.iter().position(|d| *d == name) {
                Some(i) => {
                    drop.remove(i);
                }
                None => out.push((name, args)),
            }
        }
        t = rest;
    }
    out
}

/// The variable row `t` ends in, if open.
fn row_tail(types: &frontend::Types, mut t: Type) -> Option<VarId> {
    loop {
        match types.node(t) {
            TypeNode::RowExtend(_, _, rest) => t = rest,
            TypeNode::Var(id) => return Some(id),
            _ => return None,
        }
    }
}

