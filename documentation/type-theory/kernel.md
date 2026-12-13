# The observational kernel

**Status:** plan step 1 of issue #406, a separate crate, `crates/kernel`.
Since #634 `ares check`, `ares build` and `ares run` hand it every module
the frontend accepts (section 7).
**Date:** 2026-11-10, section 7 2026-12-13.
**Scope:** what the kernel checks, the Ares it reads, how it
computes, and where it departs from the published system.

---

## 1. Purpose

Issue #406 makes Ares dependently typed with observational equality, after
Pujet and Tabareau's TT^obs ("Observational Equality: Now for Good", POPL
2022; "Impredicative Observational Equality", POPL 2023). Step 1 of its plan is
a kernel that implements the theory on its own, so the rules can be tried and
tested before the frontend's checker grows into them (steps 2 to 4).

The milestone the plan sets is rationals over a user-defined binary `Integer`
with respectful quotient elimination. It is `crates/kernel/scripts/RATIONALS.ares`.

## 2. Layout

| Module | Job |
|---|---|
| `level` | universe levels, `imax`, the case split that decides `<=` |
| `term` | core terms with de Bruijn indices, printing, shifting |
| `signature` | the checked globals and inductive declarations, and the axioms each rests on |
| `nbe` | evaluation to values and read-back (normalisation by evaluation) |
| `inductive` | constructor and recursor types, iota reduction |
| `observational` | the computation of `a ~ b` and `@cast` |
| `conversion` | typed definitional equality |
| `syntax` | lowering of a module the frontend parsed to the kernel's input |
| `prelude` | CORE's booleans and naturals, checked before every script |
| `check` | bidirectional elaboration of scripts into core terms |
| `elaborate` | the frontend's checked modules as the kernel's input (section 7) |

No external crates; the parser is the frontend's. Values are `Rc`-shared
because closures capture the terms they evaluate.

## 3. The language it reads

A script is an Ares module (#473). The kernel parses it with the frontend's
parser, where types are expressions (#406 step 3, parser half), and lowers
the tree itself; the frontend's checker rejects the dependent forms until its
elaborator takes types as terms. Every argument is explicit except where a
`_` or a left-out level stands for it:

```ares
$ @mod NAT
$ id : &{u: @l} -> (t: @Type u) -> t -> t = \x => x
$ Nat : @Type 1 = @union Zero: {}, Succ: Nat
$ add : Nat -> Nat -> Nat = \m n => Nat.elim &{.m = 1} (\_ => Nat) n (\_ r => Nat.Succ.{ r }) m
$ two : Nat = Nat.Succ.{ Nat.Succ.{ Nat.Zero } }
$ four : add two two ~ Nat.Succ.{ Nat.Succ.{ two } } = @refl (add two two)
```

- `$ name : T = e` defines and `$ name : T = @axiom` postulates. A signature's leading named parameters `(x: A) ->` are bound by the signature, as in every Ares definition (#437): `id`'s body binds only `x`. A capitalized name defines a type, `$ Frac : @Type 1 = {Integer, Pos}`.
- An inductive type is a union, its signature stating its parameters, indices and universe: `$ D : @Type 1 = @union Tag: payload, ...`, `$ D : (params) -> @Type l = @union ...`. A constructor may state its result, `Tag: {fields} -> D params indices`; the leading binders every constructor passes through unchanged are parameters, the rest indices: `$ Vec : (a: @Type 1) -> (n: Nat) -> @Type 1 = @union Nil: {} -> Vec a Nat.Zero, Cons: {m: Nat, h: a, t: Vec a m} -> Vec a Nat.Succ.{ m }`. A payload is `{}`, a bare type, or braced fields, named or not.
- Constructor `Tag` of `D` is the global `D.Tag`, written `D.Tag.{ fields }` (positional or `.f = e`) or `.Tag.{ fields }` when one constructor has that tag; its parameters are inferred. Each declaration adds `D.elim`, and, with parameters, the projections `D.eq_Tag_f` (`D.eq_Tag_argN` for an unnamed field).
- `&{u: @l, ...} ->` at the start of a signature binds levels; a use passes them as `name &{.u = l}`, or leaves them out. Kernel levels range over every level, `0` included; the surface default `n >= 1` is a kernel `k + 1`.
- Terms: `\x => e`, `\(x: A) => e`, `(x: A) -> B`, `A -> B`, `let x: T = e in b`, `(e : T)`, `a ~ b`, `f <| x` and `x |> f`. `{a, b}` is a pair where a pair type is expected and otherwise the type of pairs; `{x: A, y: B x}` is a dependent pair type; `p.0` and `p.1` project.
- Primitives: `@Type l`, `@Top`, `@tt`, `@Bottom`, `x |> @absurd` (at the type expected), `@Eq A a b`, `@refl a`, `@transp t B u t2 e`, `@cast A B e t`, `@Quot A R rr rs rt`, `@qin a`, `@qelim P f resp q`.
- An argument written `_`, and a level left out of a use, are inferred by local argument synthesis: first-order matching against the expected type and the other arguments' types, such as `trans _ _ _ e f` against `a ~ c` or `Nat.elim (\n => P n) ...`. The checker then checks the application again with the solutions by the ordinary rules, so the elaborated terms are explicit and a wrong guess only rejects (#470). Matching does not see through computation: a step that proves `a ~ b` used as `Nat.Succ.{ a } ~ Nat.Succ.{ b }` needs its endpoints written.
- The prelude (#595): before a script the kernel checks CORE's `Bool` (`true`, `false`, `not`, `&&`, `||`) and the unary naturals `@Nat` (recursor `@Nat.elim`), with numerals of any size kept as numbers (Rule Nat-Literal, #609), `+`, `-`, `*`, `<`, `>`, `<=`, `>=`, `==`, `!=` defined by recursion and computed on two numerals by machine arithmetic, `@Bool.if` for `if c => a else b`, and the integers `@Int` (`@Int.Pos.{ n }`, `@Int.NegSucc.{ n }`) with `-a` and the same operators as `@Int.+` and so on. An operator is the global of its name, or its `@Int` one when its first operand that is not numerals is an `@Int`. A script's own global may take a prelude name, which is then its own. A `Bool` where a type is expected is `b ~ true` (Rule Bool-Reflection, notation over Eq-Form), as in the frontend (#539), so `$ small : (n: @Nat) -> n < 10 -> @Nat = \p => n` is used as `small 7 (@refl true)` under either checker. The frontend folds `n == n` and `n < n` for a variable `n`; in the kernel they are lemmas proved by induction.
- `#` starts a comment.

## 4. The theory as implemented

- **Universes.** `@Type 0` is the impredicative universe of propositions; the sort of a Pi type is `imax`. Universes are not cumulative, as in CC^obs: a type lives in exactly one universe, so a type in `@Type 1` is not a type in `@Type 2` (#475).
- **Proof irrelevance.** Conversion is typed. Two values of a proposition are equal, decided from the type. Proofs are kept in the elaborated terms but evaluate to one irrelevant witness without being evaluated themselves (Note [Proofs evaluate to an irrelevant witness]). `kernel::recheck` checks a signature again from those terms alone, without the script syntax or the elaborator (#465).
- **Pi and Sigma** with eta. A Sigma of data and a proof is data (the shape a refinement desugars to).
- **Inductive types**, parameterised and indexed, in data universes, with fields that may depend on earlier fields. A recursive field is `D params indices`, or infinitely branching, `(a: A) -> D params indices`, whose induction hypothesis is a function `(a: A) -> P indices (f a)`. A field may also be a computation that returns the type, `(a: A) -> @Comp r (D params indices)` or `@Eff r (D params indices)` with neither `A` nor the row `r` mentioning the type: `@Eff r` is strictly positive, as the free monad over `r`'s operations is, and the field is a plain one, without induction hypothesis (Rule Positivity-Eff, #569). The kernel states an effect without its operations, so the elaborator records each effect label's reach, the declared types its operations mention, and a row mentions the type when one of its labels reaches it. The frontend refuses every declaration that is not strictly positive before the kernel sees it (Rule Frontend-Positivity). Types that recurse through each other are declared together as a mutual block, as in Lean: the members share their uniform parameters and universe, and each member's recursor takes a motive per member, each at a level of its own, and the methods of every member's constructors (Note [Mutual inductive types]). In a script, inductive declarations in a row, each mentioning a later one, are one block. A nested occurrence such as `List (D params)` is one more member of the block, with `List`'s constructors at `D params` as its own and a recursor `D.elim_1` (Note [Nested occurrences]). Indexed families are stored forded, as in CIC^obs: indices become parameters and each constructor gets an equality field per index; the recursor has the indexed motive and casts each method's result to the value's indices (Note [Indexed families are forded], #466). An index's type may depend on the parameters, not on earlier indices. Each declaration adds the type former, its constructors and `D.elim`, and, when it has parameters, a projection `D.eq.c.f` per constructor field from `D a ~ D a'` to the equality of that field's types (`D.eq.c.argN` for an unnamed field), as CIC^obs's `eq_c` (#477).
- **Equality** `a ~ b` computes by its type: pointwise at Pi types (function extensionality), componentwise at Sigma types, constructor-wise at inductive types, structurally at universes (contravariant Pi domains), as the relation at quotients, and as logical equivalence at `@Type 0`. It is not formed at a proposition, since two proofs are already equal by conversion; a proof inside data, such as the second component of a pair, contributes `@Top`.
- **Cast** computes by the heads of its two types, through lambdas, pairs, constructors and classes.
- **Quotients** of data by a relation proved reflexive, symmetric and transitive. `@qelim` needs the method to respect the relation.

## 5. Departures and gaps

Every rule the kernel implements, where it comes from, what theorem covers it
and where it departs, is in the theory ledger,
[`documentation/type-theory/LEDGER.md`](LEDGER.md) (#472). The code tags
each rule's implementation with `// Rule [Name]`, and
`crates/kernel/tests/ledger.rs` keeps the two in step. The main departures:

- `@cast A B e t` is convertible with `t` when `A` and `B` are convertible (Cast-Refl of CIC^obs, a conversion rule, not a reduction). TT^obs reaches `t` only through its structure; without the rule the outer respect proof of a binary quotient operation meets a stuck cast.
- Equality between two instances of one inductive type with parameters, `D a ~ D a'`, is left stuck: computing it to `a ~ a'` would make type formers injective, which is inconsistent (#477).
- Index types that depend on earlier indices are rejected (#490), as is a nested occurrence in a type with indices. Infinitely branching fields are in the Lean consistency proof; mutual blocks and nested occurrences are in the kernel but outside it, since its model has one declaration at a time (#467).
- Definitions unfold eagerly, so error messages show unfolded terms. Glued evaluation would keep the names.
- No metavariables or implicit arguments: the kernel checks elaborated terms. Scripts may leave arguments to local argument synthesis (section 3), which only fills in the script before the ordinary rules check it.

## 5.1 Axioms

`kernel::axioms` lists the postulates a global rests on, transitively and
through proofs (Lean's `#print axioms`). A script pins them with a
`# axioms: a b` line above each declaration that rests on any, which
`tests/scripts.rs` checks, so a new dependence on a postulate fails a test.
The report is complete: `kernel::recheck` checks each global in the
signature cut down to the globals it rests on, which holds no other
axiom (#582). `RATIONALS.ares` rests on none: the
ring laws it needs are proved through unary naturals (#463).

For a module the frontend checks, `ares check --axioms` prints the same
report for each definition the kernel re-checked: `g holds with only: a, b`,
or `g holds with no axioms`. The axioms there are the postulated machine
types and operations (`@Str`, `CORE.@iadd`), externs, definitions taken as
axioms at their types. A definition whose recursion is assumed to
terminate (#546) is a constant with its body checked beside it, so it holds
with what that body rests on, and the line says what it assumes:
`fib holds with only: CORE.@ieq, CORE.@iadd, CORE.@isub (assuming its
recursion terminates)`, and `(assuming the recursion of fib terminates)` for
a definition that uses `fib`. Under `--axioms` the claim is checked, not
argued: every global a definition holds with is checked again in the
signature cut down to what it rests on, as `kernel::recheck` does for a
script, and a failure is reported as a compiler bug (#634). A plain
`ares check` skips that work.

## 6. Next steps

Plan step 2 is done: `documentation/syntax/ares.y` has one grammar for types and
expressions, and every corpus file groups as it did under the separate type
grammar. The parser in `crates/frontend` reads type positions as expressions
too (#473), which is how the kernel reads Ares; the checker still takes the
`Ty` view of them and rejects the dependent forms. Step 3 grows the
frontend's Algorithm W into a bidirectional elaborator with NbE conversion,
for which this kernel is the reference.

## 7. Checking what the frontend accepts

Kernel scripts are a stage, not where #406 ends: the goal is one language,
with the kernel as the one trusted checker (#634). The path is the de Bruijn
criterion, as in Lean, Coq and Agda: the frontend checker stays the one users
meet, and every definition it accepts is elaborated to the kernel's input and
checked again by the kernel. A definition the frontend accepts and the kernel
rejects is a compiler bug, and `ares check`, `ares build` and `ares run`
fail with an error that says so (section 7.1).

`kernel::elaborate` reads the frontend's checked tree with what its checker
decided:

- A `&{..}` field is an explicit binder, ahead of the explicit
  parameters wherever its `&` stands, as the desugarer passes it (one whose
  type names an explicit parameter before it is named). At a use, a type, size or row
  field is what the checker solved it to, read off the use's type against
  the callee's written signature, else a `_`; the use is ascribed its type
  too: `(cons @Int 2 : @Int -> Vec @Int 2 -> Vec @Int 3)`. At an operator
  the checker's type is its application's, so the walk starts past the
  operands, and a field only an instance's class mentions, `e` in
  `when : &{c t e: @Type, .., d: IToResult c t e} -> ..`, is read off the
  type the checker required of the instance at that use. An instance
  field is the instance the checker resolved, and a blessed interface
  (`.[i]`, `1.2i`) its field.
- A variable the checker leaves unsolved because nothing fixes it, the
  element type of `[]` in `is_empty []` or the result of an operation
  whose continuation is dropped, may be any closed type. A definition the
  kernel refuses for an argument it cannot infer, or whose elaboration
  meets such a variable, is elaborated again with each one closed: a size
  is `0`, a type `@Unit`, or `@Type n` at level `n + 1`. That elaboration
  is kept only when the kernel checks it.
- A union is an inductive type, its constructors' `&` fields leading their
  fields; a struct is a one-constructor inductive with a projection `D.f` per
  field, so `e.f` is `D.f ps e`. A field whose type mentions earlier
  fields has a dependent projection, each earlier field in its type that
  field's projection of the same value: `s.items : Vec a s.len` for
  `Sized a` with `len: @Nat, items: Vec a len` (Note [Dependent
  projections]). A match is the kernel's match, lowered to the
  recursor, so the frontend's index refinement (Frontend-Index-Refinement) is
  checked by the recursor's typing rule in each instance: `map` and `eval` in
  `examples/INDEXED_FAMILIES.ares` go through it.
- Types that use each other, `Expr` with a field of type `Stmt` and back,
  are one mutual block, found while elaborating as Tarjan's algorithm finds
  strongly connected components (Note [Types that recurse through each
  other]).
- A type that holds itself in a tuple (`{ @Int, Opt Tree }`), in a builtin
  container (`@Vec Json`), under a location (`@TVar (Opt Node)`), or nested
  under a computation (`A -> <r> List D`) holds it in a plain field,
  without an induction hypothesis, when the field is strictly positive
  read compositionally, by the frontend's table of the builtin formers:
  `@Vec`, `@Future` and `@Tensor` hold their elements, `@TVar` and `@Chan`
  hold nothing (Rule Positivity-Former, Note [Builtin formers and pairs are
  strictly positive]).
- A match the kernel's match does not take in one step, with nested
  patterns, literals and ranges, tuples, sequence pieces, guards,
  alternatives or several arguments, is compiled to a case tree of kernel
  matches and `if`s, as OCaml and GHC compile theirs from a clause matrix.
  Each value a match takes apart is a variable, so a nested match refines
  its indices too. A value whose size index is not a variable,
  `v : Vec a (n + 1)` in `tail`, is matched with that index generalised:
  the match is on `w : Vec a i` with an equation `i ~ n + 1`, which in the
  `Cons` arm is `k + 1 ~ n + 1`, so `k ~ n` as the successors are walked,
  and each field whose type mentions `k` is cast along it to the type the
  frontend gives it; an arm whose index can never meet the value's is
  `@absurd` of its equation (Note [Matches on indices that are not
  variables]). A literal is tested by the prelude's `==` and `<=` on
  `@Nat` and `@Int` and by a postulated comparison on another machine
  type, and a sequence piece `[p1, .., pk]` is `k` steps of its
  `@ISeqView`, each a `SeqView.More` pattern on the view of what is left.
  A string piece of a `++` pattern, `"GET " ++ path`, is the piece of its
  bytes through the string's view, which the checker records as it does
  a sequence piece's, so no prefix test is trusted; a whole string beside
  such pieces in one column is its bytes with nothing left. The empty match, `@absurd` on a union with no constructors, is the
  kernel's match with no arms: the recursor with no methods.
- `@Nat`, `@Int`, `Bool` and CORE's `+`, `*`, `==` and `<` on `@Nat` are the
  prelude's, so sizes compute, and so are the operators the checker folds in
  types. The other machine types are postulated, and so are their literals
  and each integer cast between two of them. Externs are axioms at their
  types; `@refl`, `@transp` and `@cast A B e x` are the kernel's primitives.
  The terms the compiler provides are postulates as externs are: an
  allocation `@Array.{ n }` is `@array_alloc n`, with
  `@array_alloc : @Int -> @Array`, and a constant of the `TARGET`
  namespace is one at the type the checker gave it. `ares check --axioms`
  lists them among what a definition holds with.
- Types are named globally in the frontend, so a qualified type `M.T` is
  the declaration of `T` that module `M` sees, its own or one it imports:
  `O.Opt` under `$ @import O = ARESxOPT` is CORE's `Opt`. `M.T.{ .. }`
  with `M` a module or an alias is a literal or a pattern of `M`'s struct
  `T` (#449). A bare constructor `.Tag`, whose union the expected type
  gives, is a constructor of the union the checker found its type to be.
- Effects stay outside the kernel (#569): it types them and never runs
  them. A row is data over postulated labels, one per effect applied to its
  arguments, in the order the row is written or the checker has it, which
  instantiating a row variable keeps; `A -> <r> B` is `A -> @Comp r B`, where
  `@Comp` is `B` at the empty row and a postulated `@Eff r B` otherwise. A
  pure arrow stays the plain one, and an effect-polymorphic function used
  at `<>` has the pure type by computation. A body that performs effects is
  elaborated call by value into the monad over `@Comp` (`@pure`, `@bind`),
  each subexpression that performs one bound ahead of its use. A call whose
  row is smaller than the ambient one is lifted into it (`@lift`) with a
  proof of `@Sub`, row inclusion by `@Member` in any order, which states
  the frontend's subrow check; a function passed where more effects are allowed is
  eta-expanded and lifted, and a pure one made a computation. At the empty
  row all three are the identity, application and `@pure`, so pure code is
  unchanged. An operation is a postulate in any row that holds its effect,
  `E.op : params -> own -> (r: @Row) -> @Member (E params) r -> Arg -> @Comp r Res`,
  and a handler of effects `E1 .. En` one from the return clause and one
  method per operation, each resuming with `k : Res -> @Comp r b`, to a
  map from computations in `<E1 .. En | r>` to ones in `r`. An operation a
  handler names no clause for is performed again in the handler's row, as
  an outer handler of the same effect serves it. A method takes the
  operation's own types first, and the opaque type a clause sees for each,
  "`a` of `Stm.read`", is that binder: the checker records the type each
  clause sees its operation at. A row that names an
  effect without its arguments, `<Async>`, has the ones the checker
  inferred: the definition's type is the checker's, and each argument it
  generalises is one more field after the `&` ones, a type or a row, which
  a use solves as it solves the written fields.
  The postulates are read in the free monad over the row's operations, a
  handler as its fold (Rule Effect-Postulates), so a type may hold the
  rest of a computation that returns it, as `Step` in ARESxASYNC does. That
  model needs `@Eff r B` at the larger of `B`'s level and the row's,
  as the frontend sizes an effectful arrow; the postulate is at `B`'s,
  since universes are not cumulative and `@Comp r B` is `B` at the empty
  row (#569).
- A literal the checker built through a blessed interface is built
  through its instance, as the desugarer builds it: `[a, b]` hands the
  `@Vec` of its elements, `@vec_push` onto `@vec_new`, to the `@ISeqLit`
  instance's `of_vec`, a range calls its `@IRange` or `@IRangeFrom`
  instance, a slice its `@ISlice`, and a numeral, string or real expected
  as another type its `@IIntLit`, `@IStrLit` or `@IRealLit`. The
  instance's own type fields are read off the type the literal builds,
  its interface's last parameter. An interpolated string is the reading
  the checker chose for it. A string the checker built as `@Code`, a
  quotation, is what its instance builds marked as written in its module,
  `@quote "M" code`, as the desugarer marks it; `@quote` is an extern.
- A record is the nested pairs its row computes to. A record row is data,
  `@Fields.Empty` or `@Fields.Extend.{ l, t, r }` with each field name a
  postulated `@Field`, and `@Rec (Extend l t r)` is `{@Slot l t, @Rec r}`,
  so records of the same types under other names differ. Fields are
  sorted by name, the row variable last: a field is a projection at its
  position, a literal, an update or an extension the pairs in that order,
  and a record pattern a projection per field, `..rest` the record of the
  ones it leaves. Instantiating a row variable puts its fields after the
  written ones, so such a use is eta-expanded with the permutation to the
  sorted order; a struct passed where a record is expected is the record of
  its projections, and so is the `..rest` of a record pattern on a struct,
  of the fields the pattern leaves, at the record type the checker gave
  it; and an argument the checker promoted (`f {1, 2}`) the
  record of its components. A binder that takes its value apart, a
  signature's record parameter included, is a case tree of one row.
- A sized tensor `@Tensor n a` is a postulated machine type, and a literal
  expected as one is built from two postulates, `@Tensor.nil` at size `0`
  and `@Tensor.cons` from size `n` to `n + 1`, so the kernel computes its
  size; a range expected as a tensor is the literal of its elements. An
  index `t.[i]` is the `@IIndex` instance's field, the instance's own
  fields solved from the site's type through the interface's one field.
- A C-layout struct (`@struct @extern "C"`) is an inductive as any other
  struct is: its layout is the runtime's business. A C union is not.
- A `let` stays transparent in types, as in the frontend: inside a type,
  `n` after `let n = 3` is the size `3`, and `b` after `let b = n < 4` the
  prelude's `3 < 4`, though the `let` binds an `@Int` and a `Bool`.
- General recursion is assumed to terminate (#546), as Lean takes a
  `partial def`: a definition that recurses other than structurally is a
  constant at its type, and its body is checked against that type with the
  constant in scope. Of definitions that recurse through each other, the
  one used while its body is being elaborated is the constant and the rest
  are ordinary definitions. A recursive local `let` is lifted to such a
  constant, over the locals its value and type capture, each at the type
  the elaboration states for it. `ares check --kernel` prints such a
  definition as checked, assuming its recursion terminates.
- Levels are the checker's. A frontend level is 1 or more and a kernel
  level 0 or more, so a frontend level variable `v` is the kernel's
  `v + 1` over a level parameter: each level variable a definition's type
  generalises, a bare `@Type`'s or a named `u: @l`, is a level parameter of
  the definition, and a use leaves its levels to the kernel's spine, which
  infers them from the arguments' types, or takes the least where nothing
  fixes one, as the frontend does. A declared type is at the closed form of
  its universe over its parameters' levels, so `Box (@Type 1)` is `Box` at
  level 1; the machine types over types, the effect monad, record slots, an
  effect's parameters and an operation's own types are level-polymorphic
  the same way. A type-level function with a parameter at a bare `@Type` is
  unfolded at each saturated use, as the frontend unfolds it. Constraints
  between a definition's levels (an `if`, or inferred ones) are not stated
  by level parameters, so such a definition is named.

What the kernel cannot state yet is named, not hidden: `ares check --kernel`
prints each definition as `checked`, or `not checked` with why (tensor
builtins, patterns and slices; proofs of `&` propositions, #540).
A definition whose body is the problem is
an axiom at its type, so what uses it is still checked. One departure is
named rather than reported: the frontend equates sizes by their normal form
(`n + n` is `2 * n`), and the kernel's conversion only computes, so a
definition that needs a ring law is put down to that until the elaboration
passes the proofs (#549). So is effect rows ordered differently inside a
type, which the elaboration does not yet convert. A struct the frontend's
bridge equates with a record away from an argument is named too, but no
longer occurs in the corpus: a field read off a parameter without an
annotation now waits for the parameter's type, so the parameter is the
struct it meets, not a record bridged to it. `crates/ares/tests/kernel_recheck.rs` runs the
re-check over the library and every example.

Over the examples, the library and every application module the kernel
checks about 4500 definitions, about 470 of them assuming their recursion
terminates, takes about 800 externs as axioms, and names about 26, each
in a category that needs a decision. The
re-check has found two frontend gaps so
far: a `&{e: @Type}` field passed where a declaration takes a `@Row`, and an
index of a family at a bare `@Type` that took a type at any level, which
the frontend now refuses. Next: the decisions the named categories need,
then retiring `check.checker` and the scripts (#634).

### 7.1 In `ares build` and `ares run`

`ares check` re-checks the root module's definitions and the imported ones
they reach, and reports on each (`--kernel`, `--axioms`). `ares build` and
`ares run` re-check every module of the program, each once, as the step
`KERNEL CHECKING`, after the frontend's check and before code generation
or the run (`kernel::elaborate::recheck_units`). A rejection fails the
command with the compiler-bug error; a named definition is not an error,
since it is an axiom at its type and what uses it is still checked.

Each module's verdict is cached in `ares-artifacts/kernel/<module>.ok`
beside the root file, under a key of the compiler (its version and its
executable's size and time), the module's source and the sources of every
module it can reach. A module whose key matches is trusted: its
definitions are not checked again, and one that another module uses goes
to the kernel as an axiom at its type, its body neither elaborated nor
checked, but for a definition that returns a type, which conversion may
need to unfold. An axiom only takes definitional equalities away, so a
verdict reached against trusted modules holds of the whole program; a use
that needed a body to unfold fails, and the driver then re-checks the
whole program with nothing trusted before it reports anything (Note
[Units re-checked before] in `elaborate.rs`). So a build that changed
nothing re-checks nothing, and one that changed a module re-checks that
module and the ones that import it.

There is no option to turn the re-check off. The hidden flag `--no-kernel`
skips it in `build` and `run`, for bisecting a compiler bug it reports.

Cost, release build, the cache empty, after #667's first steps
(2026-12-13). Instructions are counted with callgrind, so they do not
depend on the machine's load:

| Program | frontend (`run --no-kernel`) | kernel step | share |
|---|---|---|---|
| the corpus (every example imported by one root) | 1.4 s | 0.2 to 0.3 s | about 20% |
| alec (`applications/alec`), time | 0.45 s | 0.75 s | about 170% |
| alec, instructions | 4.5 G | 6.5 G (10.9 G before #667) | about 146% (243% before) |

The kernel's work is counted in steps (`kernel::steps`: each term checked
or inferred, each conversion decided); `ares check --kernel` prints them.
Over the library and the examples it takes about 275 steps per definition
it checks, and 750515 on alec's `MAIN.ares` (1247579 before #667). Three
guards in `crates/ares/tests/kernel_recheck.rs` hold the cost: the steps
per definition over the corpus and the steps on alec, pinned with headroom
in every `cargo test`, and, under `cargo test --release`, the kernel
step's time against the rest of `ares run`: at most half on the corpus,
and at most 2.5 times on alec. Those last two guards on alec run only when
the applications are checked out.

What #667 changed so far: an effectful lambda body binds each row it uses
once, by a `let` ahead of it, rather than writing the row out at every
`@bind`, `@pure`, `@lift` and proof (Note [Rows bound once] in
`elaborate/effects.rs`; `PARSE`'s `spec_go` went from about 15000 nodes to
about 6600); the spine keeps the head's type applied to the arguments so
far; conversion takes two values that are one in memory as equal at once;
what a definition rests on is found in one walk. alec is still over the
milestone's budget of half the frontend's time. What is left of its cost
is the kernel elaborating the elaborator's output again: each application
with an argument left to the kernel goes through local argument synthesis
(Algorithm [Local argument synthesis]), and evaluation allocates. The
cache makes an unchanged or one-module rebuild pay for what changed only.

The language server does not run the kernel. Doing so on save would need
the editor's base (`lsp::analysis`) to keep each module's verdict as the
build cache does, keyed by its checked source, so an edit re-checks the
edited module and its importers, off the typing path.

