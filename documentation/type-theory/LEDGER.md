# Theory ledger

**Status:** the registry of where the kernel's theory comes from, issue #472.
**Date:** 2026-11-14.
**Scope:** every source, algorithm, rule, theorem and assumption behind
`crates/kernel`, with a status, enforced by `crates/kernel/tests/ledger.rs`.

---

The kernel implements a type theory that nobody has proved sound as a whole.
This file says, for each piece, who published it, what proves it, and where
the kernel goes past or away from the proof. A piece of code that implements
a rule says so with a tag on its own line:

```rust
// Rule [Eq-Fun]
// Algorithm [Normalisation by evaluation]
```

Prose may point at an entry with `See Rule [Name]` or `See Algorithm [Name]`.
The Lean proofs in [`consistency-proof/`](consistency-proof) tag the constructor that states a
rule the same way, as `-- Rule [Name]`, with prose allowed after it.

The test reads the tables below and checks:

- every tag and every `See` resolves to an entry;
- every rule and algorithm marked `yes` in its Code column is tagged somewhere,
  and every one marked `planned` is tagged nowhere;
- a `published` rule or algorithm names a theorem that covers it; a `deviation` names an
  issue or a theorem that covers it; a `conjecture` names an issue, and so
  does every assumption;
- every rule covered by a theorem proved in Lean is tagged `-- Rule [Name]`
  in `consistency-proof/`, and every Lean tag names a rule such a theorem covers;
- every source, theorem and issue a row names exists, and every vendored file
  is in [`references/`](references/README.md) with the SHA-256 written here.

The test cannot see whether an issue is still open. Closing one means
updating its rows here.

The design questions behind the rules, compared across systems, are the
[survey](survey/README.md).

## Statuses

| Status | Meaning |
|---|---|
| `published` | in a source, and covered by a theorem whose fragment contains it |
| `published-uncovered` | in a source, but no theorem covers it in the form the kernel uses |
| `deviation` | differs from every source; the row says how, and names an issue |
| `conjecture` | no source; names an issue |

Each published theorem covers its own fragment. Lean Consistency covers every
rule that names it at once: it is the kernel's rules together, proved consistent in Lean
(#481). It proves consistency only; normalisation and decidability of the
whole kernel are not proved, and the published theorems that give them each
cover a fragment.

Paper rule names are written as the paper prints them, so `Eq-Π` is the rule
the kernel calls `Eq-Pi`. "Not checked" in a Where column means the location
was not verified against the text, because the source is not vendored.

## Sources

[`references/`](references/README.md) holds the vendored files. A source that may not be
redistributed, or that is not fetched yet, has `-` for its path and hash.

| Key | Citation | DOI or URL | Vendored | SHA-256 | Licence |
|---|---|---|---|---|---|
| PT22 | Pujet, Tabareau. Observational Equality: Now for Good. POPL 2022 | https://doi.org/10.1145/3498693 | PT22/paper.pdf | c10ae7c3ad9779e7215d21c0576e7f881242f818b074126d9b5531de74153351 | CC-BY-4.0 |
| PT23 | Pujet, Tabareau. Impredicative Observational Equality. POPL 2023 | https://doi.org/10.1145/3571739 | PT23/paper.pdf | 7a40dfcb0c56a3c7c08826e3a914bb0cbc0f5022b5b2ddb9e18e31004114665d | CC-BY-4.0 |
| PLT25 | Pujet, Leray, Tabareau. Observational Equality Meets CIC. TOPLAS 47(2) 2025, the journal version of PT24 | https://doi.org/10.1145/3719342 | PLT25/paper.pdf | 15ffdd3de370ce7cb4f57565c57ceb22c8aba8560190b34816d11f42ee059e0d | CC-BY-4.0 |
| Puj22 | Pujet. Computing with Extensionality Principles in Type Theory. PhD thesis, Nantes Université 2022 | https://hal.science/tel-03923041 | Puj22/paper.pdf | 11cd792f3dd0c5e8ce7dab6b274262475ba6ff369342ff00331832e95d055c2b | CC-BY-NC-ND-4.0 |
| AC20 | Abel, Coquand. Failure of Normalization in Impredicative Type Theory with Proof-Irrelevant Propositional Equality. LMCS 16(2) 2020 | https://doi.org/10.23638/LMCS-16(2:14)2020 | AC20/paper.pdf | a7279158c5d217cf2fe1657a27856d2aec60337123d9b58eb77d3dfd18bc3de5 | CC-BY-4.0 |
| Lean4 | The Lean 4 kernel, src/kernel/level.cpp, commit 84c7f508f95c62aaa5049cf220f7279d3fcfde1a | https://github.com/leanprover/lean4/blob/84c7f508f95c62aaa5049cf220f7279d3fcfde1a/src/kernel/level.cpp | Lean4/level.cpp | 34526f1009b9c9a08c9944950976bb6b6036d279e38a35eaaf1221ed9f5ceb3b | Apache-2.0 |
| PT24 | Pujet, Tabareau. Observational Equality Meets CIC. ESOP 2024, LNCS 14576, pp. 275-301 | https://doi.org/10.1007/978-3-031-57262-3_12 | PT24/paper.pdf | dfca4534381a6bf4649c41f26a416ad562d6b772441c07676c0d37fcc5cad819 | CC-BY-4.0 |
| MU21 | de Moura, Ullrich. The Lean 4 Theorem Prover and Programming Language. CADE 2021, LNCS 12699, pp. 625-635 | https://doi.org/10.1007/978-3-030-79876-5_37 | MU21/paper.pdf | 501866908f06b30a165662e5ca6a94e89a988dc09fa94426ff6259714612e938 | CC-BY-4.0 |
| SLK24 | Sirman, Lennon-Bertrand, Krishnaswami. Implementing a Type Theory with Observational Equality, Using Normalisation by Evaluation. TYPES 2024, LIPIcs 336 | https://doi.org/10.4230/LIPIcs.TYPES.2024.5 | SLK24/paper.pdf | b880a8614914151a3f022c7b7f132e8f0a539841aa84629a31358e6c4a6ed171 | CC-BY-4.0 |
| SLK24-Conversion | Sirman. observational-type-theory, src/Conversion.hs, commit 53982dc5093f69db83a157367c2d40aadbdcd039 | https://github.com/matthew-sirman/observational-type-theory/blob/53982dc5093f69db83a157367c2d40aadbdcd039/src/Conversion.hs | SLK24code/Conversion.hs | 2d100d5dde8dfba0e2457aa270ae8f7f38556211f83c05ba24e84ee2abf9ebbf | BSD-3-Clause |
| SLK24-Eval | Sirman. observational-type-theory, src/Eval.hs, commit 53982dc5093f69db83a157367c2d40aadbdcd039 | https://github.com/matthew-sirman/observational-type-theory/blob/53982dc5093f69db83a157367c2d40aadbdcd039/src/Eval.hs | SLK24code/Eval.hs | 72b38d728be06a5b5c3776ddd5ff38479f3323080e403d41890d60b392b28a93 | BSD-3-Clause |
| smalltt | Kovács. smalltt, README.md, commit ea99b0f478e50dcb81ea19e40bfb4262339b22aa | https://github.com/AndrasKovacs/smalltt/blob/ea99b0f478e50dcb81ea19e40bfb4262339b22aa/README.md | smalltt/README.md | 0ae84e3f07972c8678f1e6168bf9f6b4d989b64f75e0d25b5e028a96b228f2e4 | MIT |
| Lean4-quot | The Lean 4 kernel, src/kernel/quot.cpp, commit 84c7f508f95c62aaa5049cf220f7279d3fcfde1a | https://github.com/leanprover/lean4/blob/84c7f508f95c62aaa5049cf220f7279d3fcfde1a/src/kernel/quot.cpp | Lean4/quot.cpp | 500621538bfa97cd63ebf0c4b0e111b69232f5d4fa34aa56b5f6482599782627 | Apache-2.0 |
| Lean4-inductive | The Lean 4 kernel, src/kernel/inductive.cpp, commit 84c7f508f95c62aaa5049cf220f7279d3fcfde1a | https://github.com/leanprover/lean4/blob/84c7f508f95c62aaa5049cf220f7279d3fcfde1a/src/kernel/inductive.cpp | Lean4/inductive.cpp | 6f0d3c5d31fc67ae58d727b12dc989d524fadc1bddc79e45d0e7589a6a207c79 | Apache-2.0 |
| Lean4-type-checker | The Lean 4 kernel, src/kernel/type_checker.cpp, commit 84c7f508f95c62aaa5049cf220f7279d3fcfde1a | https://github.com/leanprover/lean4/blob/84c7f508f95c62aaa5049cf220f7279d3fcfde1a/src/kernel/type_checker.cpp | Lean4/type_checker.cpp | 8bfd17c68b0abf76efdaa8c5ad250e7b9f5c87f35ca59a570df7acbcfea7785d | Apache-2.0 |
| Lean4-Prelude | Lean 4, src/Init/Prelude.lean, commit 84c7f508f95c62aaa5049cf220f7279d3fcfde1a | https://github.com/leanprover/lean4/blob/84c7f508f95c62aaa5049cf220f7279d3fcfde1a/src/Init/Prelude.lean | Lean4/Prelude.lean | fa2c883cf69beadc203c1d9c33a72b750bf11959d9f460d7c2febfb390c63acd | Apache-2.0 |
| Lean4-Core | Lean 4, src/Init/Core.lean, commit 84c7f508f95c62aaa5049cf220f7279d3fcfde1a | https://github.com/leanprover/lean4/blob/84c7f508f95c62aaa5049cf220f7279d3fcfde1a/src/Init/Core.lean | Lean4/Core.lean | c59ce725905c3878be557a5569ccbda9fa7affedfb28b2b930429eb245c1263c | Apache-2.0 |
| Lean4-CollectAxioms | Lean 4, src/Lean/Util/CollectAxioms.lean (`#print axioms`), commit 84c7f508f95c62aaa5049cf220f7279d3fcfde1a | https://github.com/leanprover/lean4/blob/84c7f508f95c62aaa5049cf220f7279d3fcfde1a/src/Lean/Util/CollectAxioms.lean | Lean4/CollectAxioms.lean | b39bd22253a76816ee6d24284e69674d0b491be343fd71f9ee9376833d1485f6 | Apache-2.0 |
| Rocq-uGraph | The Rocq kernel, kernel/uGraph.ml, commit dd62e3cfb7999a10b091000ec33b5c8a185b2326 | https://github.com/rocq-prover/rocq/blob/dd62e3cfb7999a10b091000ec33b5c8a185b2326/kernel/uGraph.ml | Rocq/uGraph.ml | 6bf3f594e16ca686f7144ff946f983cd264de6b299b71c32fc6a6de24d97425f | LGPL-2.1 |
| nanoda-level | nanoda_lib, an independent Lean 4 type checker in Rust, src/level.rs, commit 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 | https://github.com/ammkrn/nanoda_lib/blob/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929/src/level.rs | nanoda/level.rs | a1afb0638fd9f427c6e7693ea44498b9775bd619bb6fff3bdc44dc52f1d587ad | Apache-2.0 |
| nanoda-tc | nanoda_lib, an independent Lean 4 type checker in Rust, src/tc.rs, commit 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 | https://github.com/ammkrn/nanoda_lib/blob/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929/src/tc.rs | nanoda/tc.rs | 1c74274ec2d979796f2dfa73e93d63db54cbb4ac388d283fda28e472dcd96781 | Apache-2.0 |
| AMS07 | Altenkirch, McBride, Swierstra. Observational Equality, Now! PLPV 2007 | https://doi.org/10.1145/1292597.1292608 | - | - | ACM copyright, link only |
| Flo62 | Floyd. Algorithm 97: Shortest Path. Communications of the ACM 5(6) 1962 | https://doi.org/10.1145/367766.368168 | - | - | ACM copyright, link only |
| ST14 | Sozeau, Tabareau. Universe Polymorphism in Coq. ITP 2014 | https://doi.org/10.1007/978-3-319-08970-6_32 | - | - | Springer copyright, link only |
| BS91 | Berger, Schwichtenberg. An Inverse of the Evaluation Functional for Typed λ-calculus. LICS 1991 | https://doi.org/10.1109/LICS.1991.151645 | - | - | IEEE copyright, link only |
| Coq96 | Coquand. An Algorithm for Type-Checking Dependent Types. Science of Computer Programming 26, 1996 | https://doi.org/10.1016/0167-6423(95)00021-6 | - | - | Elsevier copyright, link only |
| AC05 | Abel, Coquand. Untyped Algorithmic Equality for Martin-Löf's Logical Framework with Surjective Pairs. TLCA 2005 | https://doi.org/10.1007/11417170_4 | - | - | Springer copyright, link only |
| PTu00 | Pierce, Turner. Local Type Inference. TOPLAS 22(1) 2000 | https://doi.org/10.1145/345099.345100 | - | - | ACM copyright, link only |
| DK21 | Dunfield, Krishnaswami. Bidirectional Typing. ACM Computing Surveys 54(5) 2021 | https://doi.org/10.1145/3450952 | - | - | ACM copyright, link only |
| Dyb94 | Dybjer. Inductive Families. Formal Aspects of Computing 6(4) 1994 | https://doi.org/10.1007/BF01211308 | - | - | Springer copyright, link only |
| GCST19 | Gilbert, Cockx, Sozeau, Tabareau. Definitional Proof-Irrelevance without K. POPL 2019 | https://doi.org/10.1145/3290316 | GCST19/paper.pdf | 3b14f8d2c37705def11232369b9c0da7c3680f3a463e5b06b5d156ed77387e8e | CC-BY-NC-SA-4.0 |
| sott | Atkey. sott, Simplified Observational Type Theory, commit 65f684453910d6988f1e5c825ac8e6ee27927469 | https://github.com/bobatkey/sott/tree/65f684453910d6988f1e5c825ac8e6ee27927469 | - | - | no licence, link only |
| LJB01 | Lee, Jones, Ben-Amram. The Size-Change Principle for Program Termination. POPL 2001 | https://doi.org/10.1145/360204.360210 | - | - | ACM copyright, link only |
| Ahm18 | Ahman. Handling Fibred Algebraic Effects. POPL 2018 | https://doi.org/10.1145/3158095 | Ahm18/paper.pdf | b46c9db975a32f686f4dc465504d4b5b894bc9c1d9918b17ef3890aeb4cd78e1 | CC-BY-4.0 |
| AHMM17 | Ahman, Hriţcu, Maillard, Martínez, Plotkin, Protzenko, Rastogi, Swamy. Dijkstra Monads for Free. POPL 2017 | https://doi.org/10.1145/3009837.3009878 | AHMM17/paper.pdf | 7ee44014b71c48915879d6baddb40e32dc630d600e7c18a92727571069be2ead | CC-BY-4.0 |
| Cap05 | Capretta. General Recursion via Coinductive Types. LMCS 1(2) 2005 | https://doi.org/10.2168/LMCS-1(2:1)2005 | Cap05/paper.pdf | 7841cee031bc4e47563cac8d9b1ea2a10dc143d388d4dcca99a1fc1bff445db4 | CC-BY-ND-2.0 |
| PT20 | Pédrot, Tabareau. The Fire Triangle: How to Mix Substitution, Dependent Elimination, and Effects. POPL 2020 | https://doi.org/10.1145/3371126 | - | - | ACM copyright, link only |
| PT18 | Pédrot, Tabareau. Failure is Not an Option: An Exceptional Type Theory. ESOP 2018 | https://doi.org/10.1007/978-3-319-89884-1_9 | - | - | HAL deposit without a licence, link only |
| AGP16 | Ahman, Ghani, Plotkin. Dependent Types and Fibred Computational Effects. FoSSaCS 2016 | https://doi.org/10.1007/978-3-662-49630-5_3 | - | - | Springer copyright, link only |
| Ahm17 | Ahman. Fibred Computational Effects. PhD thesis, University of Edinburgh 2017 | https://arxiv.org/abs/1710.02594 | - | - | arXiv non-exclusive licence, link only |
| Vak15 | Vákár. A Framework for Dependent Types and Effects. arXiv 2015 | https://arxiv.org/abs/1512.08009 | - | - | arXiv non-exclusive licence, link only |
| Bra13 | Brady. Programming and Reasoning with Algebraic Effects and Dependent Types. ICFP 2013 | https://doi.org/10.1145/2500365.2500581 | - | - | ACM copyright, link only |
| GM10 | Gonthier, Mahboubi. An Introduction to Small Scale Reflection in Coq. Journal of Formalized Reasoning 3(2) 2010 | https://doi.org/10.6092/issn.1972-5787/1979 | - | - | not fetched, link only |
| AAG05 | Abbott, Altenkirch, Ghani. Containers: Constructing Strictly Positive Types. Theoretical Computer Science 342(1) 2005 | https://doi.org/10.1016/j.tcs.2005.06.002 | - | - | Elsevier copyright, link only |
| PP09 | Plotkin, Pretnar. Handlers of Algebraic Effects. ESOP 2009, LNCS 5502 | https://doi.org/10.1007/978-3-642-00590-9_7 | - | - | Springer copyright, link only |
| XZHH20 | Xia, Zakowski, He, Hur, Malecha, Pierce, Zdancewic. Interaction Trees: Representing Recursive and Impure Programs in Coq. POPL 2020 | https://doi.org/10.1145/3371119 | - | - | not fetched, link only |

## Theorems

| Theorem | Source | Where in source | Fragment | Proof |
|---|---|---|---|---|
| PT22 Normalisation | PT22 | Corollary 3.6 | TT^obs of Figs. 1 to 4: Π with cumulative annotations, ∃ in Ω, N, ⊤, ⊥, ∼, transp, cast; hierarchies 𝒰ᵢ and Ωᵢ | Agda |
| PT22 Decidability | PT22 | Section 3.4 | as PT22 Normalisation | Agda |
| PT22 Consistency | PT22 | Theorem 3.7, by the setoid model of Theorem 3.10 | as PT22 Normalisation | paper |
| PT22 Quotients | PT22 | Section 4.1 | TT^obs with quotients by a proof-irrelevant equivalence; "not formalized" | paper-sketch |
| PT22 Sigma | PT22 | Section 4.4 | TT^obs with relevant Σ-types; rules given, metatheory not replayed | paper-sketch |
| PT23 Decidability | PT23 | Theorem 3.2 and Section 3.4 | CC^obs: one impredicative Ω, finitely many 𝒰ᵢ (no cumulativity), Π with sort ℛ(s, s′), & in Ω, N, ⊤, ⊥, ∼, transp, cast | Agda |
| PT23 Consistency | PT23 | Theorem 5.4, by the standard model of Theorem 5.3 | as PT23 Decidability | paper |
| PLT25 Decidability | PLT25 | Theorem 5.6 | CIC^obs restricted to Π, N and universes, with Cast-Refl in conversion | Agda |
| PLT25 Consistency | PLT25 | Theorem 6.5 | CIC^obs with its scheme of parameterised inductive types (Section 4.1) | paper |
| Puj22 Cast-Refl decidability | Puj22 | Theorem 5.1.2, Section 5.1.4 | CC^obs with Cast-Refl decided during conversion | Agda |
| Lean Consistency | - | `consistency-proof/Proofs/Consistency.lean`, `consistent₁` to `consistent₄` and `consistent_poly` | every rule below that names it, at once, as `Deriv` in `consistency-proof/Proofs/Typing.lean` (Bool-Reflection as a rule derived from it, in `consistency-proof/Proofs/Booleans.lean`, and Nat-Literal as equations derived from it, in `consistency-proof/Proofs/Numerals.lean`), over any signature of inductive declarations, each a mutual block (`SigOk`), for each bound on the universes with a model (four are built); levels are numbers, and a level-polymorphic derivation is its instances; the differences from the kernel are listed in `consistency-proof/Proofs/Syntax.lean` | Lean |
| Lean Level comparison | - | `consistency-proof/Proofs/Levels.lean`, `Lvl.leq_sound`, `Lvl.leq_complete`, `Lvl.leq_fuel` and `Lvl.leq_iff` | Algorithm [Level comparison by case split], transcribed with fuel: a yes holds under every assignment, every inequality that holds under every assignment gets a yes, and the splits are at most `Lvl.measure` deep, so the kernel's recursion ends | Lean |
| AC20 Non-normalisation | AC20 | Introduction and Section 2 | an impredicative Prop, proof-irrelevant equality, and a cast that reduces when its two types are definitionally equal: normalisation fails for open terms | paper |

## Algorithms

| Algorithm | Source | Where in source | Status | Covered by | Issue | Code |
|---|---|---|---|---|---|---|
| Normalisation by evaluation | BS91, Coq96 | not checked: not vendored | published-uncovered | - | - | yes |
| Bidirectional checking | PTu00, DK21 | not checked: not vendored | published-uncovered | - | - | yes |
| Typed conversion | AC05, PLT25 | PLT25 Fig. 7, algorithmic conversion; AC05 not checked: not vendored | published-uncovered | - | - | yes |
| Glued evaluation | smalltt | README.md, Glued evaluation and Approximate conversion checking: top-level definitions unfold lazily, and one head on both sides compares spines first, unfolding when they differ | published-uncovered | - | - | yes |
| Level comparison by case split | nanoda-level | level.rs:158-173, leq_imax_by_cases, the same split on a parameter being zero or not | published | Lean Level comparison | - | yes |
| Recursor generation | Dyb94 | not checked: not vendored | published-uncovered | - | - | yes |
| Transitive axioms | Lean4-CollectAxioms | CollectAxioms.lean:37-72, `collect`: an axiom, the globals in a constant's type and value, and an inductive type's constructors (line 66); the kernel adds a type's projections and recursor to its constructors | published-uncovered | - | - | yes |
| Level entailment | Flo62 | not checked: not vendored; longest paths over difference constraints between levels, for the frontend's `if` | published-uncovered | - | - | yes |
| Local argument synthesis | PTu00 | not checked: not vendored | published-uncovered | - | - | yes |

Glued evaluation changes no rule. Unfolding a definition is its definitional
equation, done later than before, and two applications of one definition to
equal arguments are equal by congruence. When the arguments differ,
conversion unfolds and compares as it did before, so it decides the same
relation. What it changes is how values read back: a type in an error keeps
the definitions it was written with.

The level comparison was attributed to Lean 4 in the code, but Lean's C++
kernel does not split cases: `is_geq_core` (Lean4, `level.cpp:483`) is a
syntactic check, sound but incomplete. nanoda_lib, an independent Lean kernel
in Rust, does split (`nanoda/level.rs:158-173`), which is the kernel's
algorithm; neither has a proof. The Lean model proves it sound and complete
for levels read as numbers (`consistency-proof/Proofs/Levels.lean`, #479):
the max-plus comparison is exact, a split keeps an inequality that holds on
both branches, and each split lowers a measure, the undecided `imax` nodes
plus the parameter occurrences. Sending `p` to `0` removes `p`, and sending
it to `p + 1` decides the `imax` it was chosen for.
Local argument synthesis fills in an argument written `_` and a level left
out of a kernel script (#470) by first-order matching against the expected
type and the types of the other arguments, as Pierce and Turner synthesise
type arguments; an argument that cannot be inferred without its type
waits until the others fix that type. It changes no rule: the application is then checked again
with the solutions, each solution by the re-checker and each argument by
conversion, so a wrong guess can only reject a script.
Transitive axioms is graph reachability over the globals each global's type
and body name, proofs included, with an inductive type resting on the other
globals its declaration gives, as Lean's `#print axioms` does. A declaration
records those globals in its `DataDecl`, and `recheck` checks the record
(#583, Note [A declaration's globals are contiguous]). That the edges
are complete (#480) is shown for each script rather than proved in
general: `recheck` checks every global in the signature cut down to the
globals it rests on, renumbered, so the global holds with only the axioms
reported for it (#582, Note [The axiom report is complete] in
`crates/kernel/src/signature.rs`). Every re-checked script, and every one
`ares check` hands to the kernel, shows it for each of its globals. That a
global checked in its cut holds in the whole signature too is weakening,
argued in that Note and tested for every signature between the two
(`a_global_holds_in_every_signature_between_its_cut_and_the_whole`, #630).
The Lean model proves it for its rules (#467,
`consistency-proof/Proofs/Weakening.lean`): a derivation over a signature
is one over any signature that holds its declarations renumbered in order,
its globals renumbered (`Deriv.mapG`), and so is a declaration's
well-formedness (`BlockWith.mapG`). That the edges are complete stays shown
per script, so the row stays published-uncovered.

## Rules

| Rule | Source | Where in source | Status | Covered by | Issue | Code |
|---|---|---|---|---|---|---|
| Univ | PT23 | Fig. 2, Univ with 𝒜(Ω, 𝒰₀) and 𝒜(𝒰ᵢ, 𝒰ᵢ₊₁) | published | PT23 Decidability, PT23 Consistency, Lean Consistency | - | yes |
| Level-Polymorphism | ST14 | not checked: not vendored | published | Lean Consistency | - | yes |
| Pi-Form | PT23 | Fig. 2, Π-Form with sort ℛ(s, s′), imax for constant levels | published | PT23 Decidability, PT23 Consistency, Lean Consistency | - | yes |
| Fun | PT22 | Fig. 2, Fun | published | PT22 Normalisation, PT22 Decidability, Lean Consistency | - | yes |
| App | PT22 | Fig. 2, App | published | PT22 Normalisation, PT22 Decidability, Lean Consistency | - | yes |
| Beta | PT22 | Fig. 4, β-red | published | PT22 Normalisation, PT22 Decidability, Lean Consistency | - | yes |
| Eta-Pi | PT22 | Fig. 3, η-Eq | published | PT22 Decidability, Lean Consistency | - | yes |
| Let | PT22 | Fig. 4, β-red; a let is a typed redex whose variable stays transparent | published | Lean Consistency | - | yes |
| Proof-Irrelevance | PT22 | Fig. 3, Proof-Irrelevance | published | PT22 Decidability, Lean Consistency | - | yes |
| Sigma-Form | PT22 | Section 4.4, Σ-types; for propositions PT23 Fig. 2, &-Form | published | PT22 Sigma, Lean Consistency | - | yes |
| Sigma-Pair | PT22 | Section 4.4, pairs and projections | published | PT22 Sigma, Lean Consistency | - | yes |
| Eta-Sigma | AC05 | not checked: not vendored | published | Lean Consistency | - | yes |
| Top | PT22 | Fig. 2, ⊤-Form and ⊤-Intro | published | PT22 Normalisation, Lean Consistency | - | yes |
| Bottom | PT22 | Fig. 2, ⊥-Form and ⊥-Elim | published | PT22 Normalisation, Lean Consistency | - | yes |
| Eq-Form | PT22 | Fig. 2, Eq-Form | published | PT22 Normalisation, PT22 Decidability, Lean Consistency | - | yes |
| Eq-Box | PT22, Puj22 | PT22 Section 4.3, the equality of □A; Puj22 Section 3.2.10, Box-Proof-Eq; a proof inside data is read as boxed | published | Lean Consistency | - | yes |
| Eq-Stuck | PT22 | Fig. 2, Eq-Form, which needs a type in 𝒰; a level parameter can leave that undecided | deviation | Lean Consistency | - | yes |
| Eq-Data-Stuck | PLT25 | Section 2.3, no computation for `Ind a ∼ Ind a'`; Section 4.1, only the eq_c projections use it | published | PLT25 Consistency, Lean Consistency | - | yes |
| Refl | PT22 | Fig. 2, Refl | published | PT22 Normalisation, Lean Consistency | - | yes |
| Transport | PT22 | Fig. 2, Transport-Ω, with the non-dependent motive the paper says suffices | published | PT22 Normalisation, Lean Consistency | - | yes |
| Cast | PT22 | Fig. 2, Cast | published | PT22 Normalisation, PT22 Decidability, Lean Consistency | - | yes |
| Eq-Fun | PT22 | Fig. 4, Eq-Fun | published | PT22 Normalisation, PT22 Decidability, Lean Consistency | - | yes |
| Eq-Pair | PT22 | Section 4.4, Eq-Pair | published | PT22 Sigma, Lean Consistency | - | yes |
| Eq-Omega | PT22 | Fig. 4, Eq-Ω | published | PT22 Normalisation, PT22 Decidability, Lean Consistency | - | yes |
| Eq-Univ | PT22 | Fig. 4, Eq-Univ | published | PT22 Normalisation, PT22 Decidability, Lean Consistency | - | yes |
| Eq-Univ-Neq | PT22 | Fig. 4, Eq-Univ-≠, with hd extended to Σ, inductive types, quotients and the sorts of a binder's sides | published | Lean Consistency | - | yes |
| Eq-Pi | PT22 | Fig. 4, Eq-Π | published | PT22 Normalisation, PT22 Decidability, Lean Consistency | - | yes |
| Eq-Sigma | PT22 | Section 4.4, Eq-Σ | published | PT22 Sigma, Lean Consistency | - | yes |
| Eq-Ctor | PT22 | Fig. 4, Eq-zero, Eq-Suc, Eq-zero-suc, Eq-suc-zero, generalised to every constructor | published | Lean Consistency | - | yes |
| Eq-Univ-Data | PT22 | Fig. 4, Eq-Univ for ℕ, extended to every inductive type without parameters | published | Lean Consistency | - | yes |
| Data-Eq-Projection | PLT25 | Section 4.1, the eq_c projections from `Ind a ∼ Ind a'` to the equality of each constructor's field types | published | PLT25 Consistency, Lean Consistency | - | yes |
| Eq-Quot-Class | PT22 | Section 4.1, π(t) ∼ π(u) reduces to R t u | published | PT22 Quotients, Lean Consistency | - | yes |
| Eq-Quot | PT22 | Section 4.1, equality of two quotient types | published | PT22 Quotients, Lean Consistency | - | yes |
| Cast-Pi | PT22 | Fig. 4, Cast-Π | published | PT22 Normalisation, PT22 Decidability, Lean Consistency | - | yes |
| Cast-Sigma | PT22 | Section 4.4, Cast-Σ | published | PT22 Sigma, Lean Consistency | - | yes |
| Cast-Univ | PT22 | Fig. 4, Cast-Univ | published | PT22 Normalisation, PT22 Decidability, Lean Consistency | - | yes |
| Cast-Ctor | PLT25 | Section 4.1, the cast rule for a constructor | published | PLT25 Consistency, Lean Consistency | - | yes |
| Cast-Quot | PT22 | Section 4.1, cast of π(t) | published | PT22 Quotients, Lean Consistency | - | yes |
| Cast-Refl | PLT25 | Fig. 3, Cast-Refl, a conversion rule | published | PLT25 Decidability, Puj22 Cast-Refl decidability, Lean Consistency | - | yes |
| Proof-Witness | PT22, AC20 | PT22 Fig. 2, the proof terms of Refl, Transport-Ω and every other proof, which the kernel keeps but never evaluates; AC20 Section 2, the loops that evaluating them would cause | deviation | Lean Consistency | - | yes |
| Bool-Reflection | GM10 | not checked: not vendored; `is_true`, the coercion from `bool` to `Prop`, `b = true`. A value of the prelude's `Bool` where a type is expected is `b ~ true`, written out as Eq-Form at `Bool`, so the re-check and the computation rules never see it; in Lean the derived rule `Deriv.boolReflect` | published | Lean Consistency | - | yes |
| Nat-Literal | Lean4-type-checker, Lean4-inductive | type_checker.cpp:596-690, `reduce_nat`: `Nat` literals, with `Nat.succ`, `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.beq` and `Nat.ble` of two literals computed on their numbers; inductive.cpp:1347-1354, `nat_lit_to_constructor`, a literal seen as `Nat.zero` or `Nat.succ` of a literal; the kernel computes the prelude's `+`, `-`, `*`, `<`, `==`, `@Nat.pred` and `@Nat.is_zero` so | published | Lean Consistency | - | yes |
| Data-Form | Dyb94, PLT25 | PLT25 Section 4.1, inductive definitions without indices, outside Ω (with indices, see Data-Ford); Dyb94 not checked | published | PLT25 Consistency, Lean Consistency | - | yes |
| Data-Ford | PLT25 | Section 4.2, Fordism: indices as parameters with one equality field per index, and a cast in each branch of a match; index types restricted to depend on the parameters only | published | PLT25 Consistency, Lean Consistency | - | yes |
| Data-Ctor | Dyb94, PLT25 | PLT25 Section 4.1; Dyb94 not checked | published | PLT25 Consistency, Lean Consistency | - | yes |
| Data-Elim | Dyb94 | not checked: not vendored | published | Lean Consistency | - | yes |
| Data-Iota | Dyb94 | not checked: not vendored | published | Lean Consistency | - | yes |
| Data-Mutual | Lean4-inductive | inductive.cpp:229-283, the types of a mutual declaration share their parameters and universe; inductive.cpp:619-700, one motive per type and the minor premises of every type's constructors in each recursor; here each motive has its own level | deviation | Lean Consistency | - | yes |
| Data-Nested | Lean4-inductive | inductive.cpp:973-1166, `elim_nested_inductive_fn`: a nested occurrence `I Ds` whose parameters mention the new types and no local variable becomes an auxiliary member of the mutual declaration, its constructors `I`'s at `Ds`; inductive.cpp:915, `restore_nested`, maps the recursors back to `I Ds`. Here the occurrence is a member as written, without the round trip, and the nested type has no indices | deviation | Lean Consistency | #467 | yes |
| Positivity-Restricted | Dyb94 | not checked: not vendored; a nested occurrence is a member of the block (Data-Nested), so every recursive field is still `D params ys` of a member | deviation | Lean Consistency | #467 | yes |
| Positivity-Branching | PLT25, Dyb94 | PLT25 Section 4.1, recursive calls in strictly positive positions, and Section 6.2, the initial algebra of a strictly positive definition; Dyb94 not checked | published | PLT25 Consistency, Lean Consistency | - | yes |
| Positivity-Eff | AAG05, XZHH20, PLT25 | AAG05 and XZHH20 not checked: not vendored; the free monad over a container, and its coinductive form the interaction trees, hold their result type strictly positively; PLT25 Section 4.1, recursive calls in strictly positive positions. A field `(a: A) -> @Comp r X` or `@Eff r X`, with `A` and `r` free of the block and `X` holding it strictly positively (a recursive occurrence, or a shape of Positivity-Former), is a plain field, without induction hypothesis | deviation | - | #467 | yes |
| Positivity-Former | AAG05, Lean4-inductive, PLT25 | AAG05 not checked: not vendored; a container holds its elements strictly positively, and a product of containers is one; inductive.cpp:973-1166, `elim_nested_inductive_fn`, where a pair is the structure `Prod`, so `D` in a pair is a nested occurrence; PLT25 Section 4.1, recursive calls in strictly positive positions. A field that holds the block strictly positively in a pair, in a builtin container (`@Vec X`, `@Future X`, `@Tensor n X`), under a builtin location (`@TVar X`, `@Chan X`, which holds no `X`) or in an argument of a declared type without indices whose fields hold that argument so (a greatest fixpoint), behind arrows whose domains are free of the block, is a plain field, without induction hypothesis | deviation | - | #467 | yes |
| Effect-Postulates | PP09, AAG05 | not checked: not vendored; PP09, a handler as the homomorphism out of the free model of an effect's operations; AAG05, that free model as a container. The elaborator postulates `@Label`, `@Eff r B` at `B`'s level, the operations and the handlers, with each effect label's reach (the declared types its operations mention, through the module's declarations), and defines `@Row`, `@Member`, `@Sub`, `@Comp` and `@pure`, `@bind`, `@lift` by a match on the row over the postulates `@Eff.pure`, `@Eff.bind` and `@Eff.lift`; none computes on an effectful computation. The machine types `@TVar a` and `@Chan a` are postulated locations, whose parameter types the store an effect reads and writes, so in the model they hold no `a` | deviation | - | #569 | yes |
| Quot-Form | PT22 | Section 4.1, A/(R, Rr, Rs, Rt) | published | PT22 Quotients, Lean Consistency | - | yes |
| Quot-Intro | PT22 | Section 4.1, π(t) | published | PT22 Quotients, Lean Consistency | - | yes |
| Quot-Elim | PT22, PLT25 | PT22 Section 4.1, Q-elim; the respect premise in PLT25 Section 7.6's direction | published | PT22 Quotients, Lean Consistency | - | yes |
| Quot-Beta | PT22 | Section 4.1, Q-elim on π(u) | published | PT22 Quotients, Lean Consistency | - | yes |
| Frontend-Univ | PT23 | Fig. 2, Univ with 𝒜(𝒰ᵢ, 𝒰ᵢ₊₁); the frontend checker's mirror of Univ, without cumulativity | published | PT23 Consistency | - | yes |
| Frontend-Level-Polymorphism | ST14 | not checked: not vendored; the frontend checker's mirror of Level-Polymorphism, with constraints between levels stated by an `if` or inferred from the body, and the uses inside a definition's own recursive group at its own levels | published-uncovered | - | - | yes |
| Frontend-Data-Level | PLT25 | Section 4.1, the fields of an inductive definition in its universe; the frontend checker's mirror of Data-Form and Data-Ctor, for structs and unions | published | PLT25 Consistency | - | yes |
| Frontend-Positivity | PLT25, Dyb94, AAG05, Lean4-inductive | PLT25 Section 4.1, recursive calls in strictly positive positions; Dyb94 and AAG05 not checked: not vendored; inductive.cpp:973-1166, a nested occurrence through a type whose parameter is positive. The frontend checker's mirror of Positivity-Restricted, Positivity-Branching, Data-Nested, Data-Mutual and Positivity-Eff, read compositionally: a struct or union, with the types and effects declared through it, occurs in its fields only as a field, in a tuple or record, as the result of an arrow whose domain is free of the block, as the result of a computation whose domain and row are free of it (an effect counts as mentioning what its operations mention), or as an argument of a type that holds that parameter strictly positively, by a greatest fixpoint over its fields or by the builtin table; never in an index or in an argument of its own recursive occurrence | deviation | - | #569 | yes |
| Frontend-Effect-Level | - | an effect, of kind `@Effect` and in no universe, has the level of the largest of its parameters' and its operations' types, and an effectful arrow's level includes its effects' arguments and the level of each effect variable, equated with its effect's when solved | conjecture | - | #544 | yes |
| Frontend-Effect-Label-Var | - | a variable of kind `@Effect` in a row is one effect: rigid in the body that binds it, and at a use solved only when one effect of the other row can be it, the equation postponed until then and an error if still postponed when the definition is checked | conjecture | - | #585 | yes |
| Frontend-Eq-Form | PT23 | Fig. 2, ∼-Form in Ω; the frontend checker's mirror of Eq-Form, for sides that are sizes, booleans or types, of one sort, two types at one level | published | PT23 Consistency | - | yes |
| Frontend-Prop-Impredicative | PT23 | Fig. 2, Π-Form with ℛ(s, Ω) = Ω; a function type whose result is a proposition is a proposition | published | PT23 Consistency | - | yes |
| Frontend-Refl | PT22 | Fig. 2, Refl; the frontend checker's mirror, with its conversion (unification, sizes as polynomials, booleans folded) | published | PT22 Normalisation | - | yes |
| Frontend-Transport | PT22 | Fig. 2, Transport-Ω, with a non-dependent motive into propositions, a lambda `\z => B` or a type-level function (bare or qualified `M.F`) applied to all its arguments but the last, checked at both ends | published | PT22 Normalisation | - | yes |
| Frontend-Cast | PT22 | Fig. 2, Cast; erased, so the cast value is the value | published | PT22 Normalisation | - | yes |
| Frontend-Let-Transparent | PT22 | Fig. 4, β-red; the frontend checker's mirror of Let, for a `let` of a size, a boolean or a type, in propositions, annotations and `(n: @Nat)` arguments | published | PT22 Normalisation | - | yes |
| Frontend-Bool-Reflection | - | a boolean `b` where a type is expected is `b ~ true`, as SSReflect's `is_true` coercion; notation over Frontend-Eq-Form at `Bool` | conjecture | - | #406 | yes |
| Frontend-Bool-Conversion | - | booleans in types compared after folding: comparisons of constant sizes or of a size with itself, and the connectives `not`, `&&` and disjunction of constants | conjecture | - | #406 | yes |
| Frontend-Prop-Field | - | a `&` field whose type is a proposition is proved at each use, erased: by evaluation, or from the hypotheses in scope read as literals (`&&` and `not` split a hypothesis and the goal, an equation of a size variable substitutes), with contradictory hypotheses proving anything | conjecture | - | #540 | yes |
| Frontend-Branch-Hypothesis | - | a branch on a value the checker evaluates assumes what it tested: `c ~ true` and `c ~ false` in the branches of `if c`, `s ~ k` in the arm `k` of a match on `s`, the negations of the literal arms above a catch-all, and `g ~ true` under a guard | conjecture | - | #540 | yes |
| Frontend-Dependent-Field | - | a struct field of type `@Nat` that later fields' types mention is a size of the value's own: a literal reads its value as a size and checks the later fields at it, a pattern binds it as a size in scope and rigid, a projection of a later field has a size nothing names, and an update gives the size and the fields that mention it together | conjecture | - | #543 | yes |
| Frontend-Index-Refinement | - | in the arm of a match on an indexed family, the constructor's stated result is unified with the scrutinee's type, the signature's variables and the enclosing arms' constructor variables bound last; the ones the equations bind are known in that arm only, the constructor variables left unbound stay rigid in it, and the match's type is the expected one; a literal arm on a size or boolean the checker evaluates refines it to the literal the same way; an arm whose equations fail or are postponed refines nothing | conjecture | - | #543 | yes |

How the deviations differ from their sources:

- **Eq-Stuck.** Equality at a type whose sort is a level that may or may
  not be `0` is left stuck, since neither Eq-Form nor Eq-Box applies until the
  level is known. No source has level parameters over an observational
  theory. Lean Consistency covers it: in each instance of a level-polymorphic
  derivation the level is a number, so the stuck equality is never formed
  (#478). (`D a ~ D a'` is
  stuck too, but that is CIC^obs's rule, Eq-Data-Stuck; until 2026-11-11 it
  reduced to `a ~ a'`, which was unsound, #477.)
- **Proof-Witness.** Every term checked against a proposition is kept in
  the elaborated term, so a signature can be re-checked (#465), but evaluates
  to one irrelevant witness without being evaluated, which is what stops
  evaluation from looping on AC20's terms. The proof terms the computation
  rules would build (the components of an equality a cast passes through)
  are that witness too.
- **Positivity-Restricted.** A restriction of the schema, not an extension:
  every recursive field is a member of the block at its own parameters, a
  nested occurrence such as `List (D params)` included (Data-Nested).
- **Data-Nested.** Lean's nested inductive types without the translation:
  Lean checks an auxiliary mutual declaration and restores `I Ds` in the
  recursors' types, where here the occurrence `I Ds` is a member of the block
  as written, with `I`'s constructors at `Ds` as its constructors (Note
  [Nested occurrences]). The two give the same recursors. The nested type
  must have no indices, and each of its fields at `Ds` must be a recursive
  field of the block or not mention it, which is strict positivity of `I` in
  that parameter checked on the instance. The Lean model covers it
  (`Proofs/Typing.lean`, `NestWith` and `iotaNest`): a nested member's
  values in its block's family are its type's values at `Ds`
  (`nestedSound` in `Proofs/Soundness.lean`, by induction on the
  declaration, on the family one way and on the value the other). The
  model asks more than the kernel: the nested type is at the block's
  universe, the block's members that `Ds` mention are declared, without
  indices and at their own uniform parameters, each field's type is `I`'s
  with `Ds` substituted as written rather than up to conversion, and
  Data-Eq-Projection is not read at a field whose type is a nested
  occurrence, since the set model's label of a type cannot record `I`'s
  code at `Ds` (which holds the label itself).
- **Data-Mutual.** Lean's mutual declarations, with one change: each
  member's motive has a level of its own where Lean's share one, so a match
  on one member gives the others the motive `\_ => @Top` whatever the
  match's own type (Note [Mutual inductive types]). The set model takes each
  motive as an arbitrary family whatever its universe, so the change adds no
  case to it, and the Lean model, where a block is one family whose indices
  start with the member's number, proves it so (`Proofs/Signature.lean`).
- **Positivity-Eff.** A strictly positive occurrence that no source
  states for the kernel's `@Eff`, a postulate: it rests on the model the
  elaborator's postulates are read in (Effect-Postulates), where `@Eff r X`
  is the free monad over `r`'s operations, a container in AAG05's sense,
  which holds `X` at its leaves only. A row that mentions the block may
  put it in an operation's result, to the left of an arrow in that model,
  so it is refused; a row mentions the block when its term does or when the
  operations of one of its labels reach a member, which the elaborator
  records since a label is postulated without them. The field has no induction hypothesis, so the recursor
  is the one a plain field gives. Interaction trees (XZHH20), the model
  once computations may diverge (`@Di`, #546, #572), hold `X` strictly
  positively too. PLT25's model admits such fields once `@Eff` is that
  inductive type; the Lean model has branching fields but no effects
  (Note [Computations are strictly positive] in
  `crates/kernel/src/check.rs`).
- **Positivity-Former.** The kernel's builtin formers are postulates, so no
  source states how they hold their arguments: the rule rests on the model
  the elaborator's postulates are read in, where a vector is a finite
  sequence and a future a value not yet there, containers in AAG05's sense,
  and a location an address that holds no value (Effect-Postulates). A pair
  is the kernel's own Sigma type, which Lean has as the structure `Prod`,
  where `D` in a pair is a nested occurrence (Data-Nested); here it is a
  plain field instead. A declared type in such a field is read as a greatest
  fixpoint over its fields, as Frontend-Positivity reads it. The field has
  no induction hypothesis, so the recursor is the one a plain field gives;
  the Lean model has neither the formers nor such fields (Note [Builtin
  formers and pairs are strictly positive] in `crates/kernel/src/check.rs`).
- **Effect-Postulates.** The sources define the free monad and its
  handlers, which compute; the kernel postulates them, so an effectful
  computation is opaque and no handler runs (#569, Note [Effects as opaque
  computations] in `crates/kernel/src/elaborate.rs`). The model is the
  free monad, a handler its fold. It needs `@Eff r B` at the larger of
  `B`'s level and the level of `r`'s effects, as Frontend-Effect-Level
  sizes an effectful arrow, where the postulate puts it at `B`'s level:
  the kernel's universes are not cumulative, so `@Comp r B`, which is `B`
  at the empty row, cannot also live at the row's level, and the frontend
  gives a row variable no level to read one from. That gap is open (#569).

The Frontend rows are the frontend checker's universe rules, which the
kernel checks again for what it reads (Note [Declaration levels] in
`crates/frontend/src/typing/unify/levels.rs`). Frontend-Data-Level mirrors
the kernel's check of each constructor field against its type's universe,
with two choices the kernel does not make: a bare `@Type` result is the least
universe that holds every member, and a member's own `&` type variable is a
field in `@Type u + 1`. Frontend-Effect-Level has no source: no effect system
in the survey (`survey/9-effects.md`) gives effects universes. It reads an
effect as the signature of its free monad, so an operation generic in a type
makes the effect large. Frontend-Effect-Label-Var has no source either:
Leijen's scoped-label rows (TFP 2005), which the frontend's row unification
follows, have no label variables. It keeps unification's answers most
general by never choosing among several: a step that would pick one label
of a row for a label variable waits, as a size equation that is not a
pattern waits (Note [Effect label variables] in
`crates/frontend/src/typing/unify/rows.rs`).

Frontend-Positivity (#569) is the frontend's side of the kernel's
positivity rules, checked on every struct and union a module declares, so a
type the kernel cannot accept is refused where it is written
(Note [Strict positivity] in `crates/frontend/src/typing/positivity.rs`). It
is the semantic reading the kernel's syntactic shapes approximate. An
occurrence under a builtin container (`@Vec D`), in a tuple (pairs the
kernel builds directly), under a location (`@TVar (Opt D)`) or nested under
a computation (`A -> <r> List D`) is a plain field in the kernel
(Positivity-Former, Positivity-Eff), so the two agree on the corpus; the
kernel is narrower for a non-uniform occurrence and a nested family with
indices, which it names instead of checking. Both read a row's effect by what its
operations reach: the kernel postulates a label without its operations, so
the elaborator records, for each effect, the declared types its operations
reach (Note [Computations are strictly positive] in
`crates/kernel/src/check.rs`). Until #569 the kernel did not, and accepted the
launcher's `Scan`, resumed in an effect whose operation returns the `Model`
that holds it. A non-uniform recursive occurrence (`Nest a` holding
`Nest {a, a}`) is strictly positive and accepted; the kernel wants the
parameters passed through. The rule is a deviation for the reasons
Positivity-Eff is one, and because the builtin table is a judgement about
postulated types that no model in the ledger states: `@Vec`, `@Tensor` and
`@Future` hold their parameter as containers do, and `@Chan` and `@TVar` are
locations. To pure code a location is an address, read and written only
through the operations of `<STM>` and `<Async>`, which the kernel takes as
opaque computations, so in its model a `@TVar a` holds no `a`: the parameter
types the store at that address. A type may then hold a location of itself
anywhere; the circle through the store gives at most a computation that does
not end, inside effectful code, as general recursion does (#546).

The proposition rows (#539) are the frontend checker's equality. Its sides
are the values the checker evaluates while it checks a type: sizes (modular
naturals, compared as polynomials over Z/2^64, as tensor sizes always were),
types, and booleans built from comparisons of sizes. A proof is erased, so
erasing it is sound only for proofs that terminate; the frontend does not
check termination yet (#546). Frontend-Bool-Reflection and
Frontend-Bool-Conversion have no source in the ledger: the first is notation,
the second evaluation of closed booleans and the two laws `n < n = false` and
`n == n = true`, which hold in Z/2^64.

Frontend-Prop-Field and Frontend-Branch-Hypothesis (#540) have no source
either. The first is propositional reasoning over the hypotheses, which a
proof term could replay with `@transp` and the eliminators of `Bool`; the
frontend builds no such term, since the proof is erased. The second is the
typing of a dependent match, which abstracts the scrutinee and gives each
arm the equation of its pattern (#543); the frontend adds the equation as a
hypothesis rather than refining the types of the arm. Both hold only while
the scrutinee or condition is a value the checker evaluates, never a
run-time value (#594).

Frontend-Index-Refinement (#543) is that refinement for the indices of a
type: the arm `Vec.Cons.{ h, t }` of a match on `v : Vec a n` is checked
knowing `n ~ m + 1`. It is the unification step of dependent pattern
matching (Coquand's, with axiom K, which proof irrelevance gives), done by
the frontend's unifier and so only for the equations it solves. The
kernel lowers a match to its recursor, where the same refinement is the
recursor's typing rule, Data-Elim, and the re-checker checks the result
(`crates/kernel/src/check/matches.rs`). Since #634 the kernel checks each
use of it in what `ares check` accepts, where the elaboration reaches the
match (`crates/kernel/src/elaborate.rs`; `map` and `eval` in
`examples/INDEXED_FAMILIES.ares`). That validates each program, not the
rule, so it stays a conjecture: a match whose scrutinee's indices are not
variables (`tail` there) is still beyond the kernel's match.

Frontend-Dependent-Field (#543) reads a struct whose later fields mention
an earlier size field as PLT25's inductive type with one constructor whose
field types depend on the earlier fields (Section 4.1). The pattern is that
constructor's eliminator with a non-dependent motive: the arm sees the size
as a variable it may not equate with anything, as Data-Elim's arm sees the
constructor's fields. A projection of a later field gives it a fresh such
variable, short of the kernel's `s.items : Vec a s.len`. It is a conjecture
for the reason Frontend-Index-Refinement is, and the kernel's scripts have
no `@struct` to compare against yet.

Bool-Reflection is the kernel's side of Frontend-Bool-Reflection (#595), and
notation in the same way: the checker writes the equality out, so the
elaborated term is an ordinary equality at the `Bool` of the kernel's prelude
(`crates/kernel/src/prelude.rs`). So Lean Consistency covers it as a derived
rule (#609): `Deriv.boolReflect` in `consistency-proof/Proofs/Booleans.lean`
types `b ~ true` by Eq-Form in any signature with a type of booleans. The
prelude adds no rule. Its `Bool`, its unary `@Nat`, its `@Int`, `if` and the
arithmetic and comparisons on them are ordinary globals the kernel checks
before every script, defined by their recursors, so `3 < 10` computes by
Data-Iota. Frontend-Bool-Conversion's two laws are not conversions in the
kernel: there `n < n ~ false` and `n == n ~ true` are lemmas, proved by
induction over `n`. The kernel's naturals are unbounded where the frontend's
sizes are modular, so the two agree only where no size wraps past 2^64.

Nat-Literal (#609) keeps a numeral as a number, as Lean's kernel keeps its
`Nat` literals: it stands for its constructor chain, which a recursor,
conversion and Eq-Ctor see one constructor at a time, and the prelude's
arithmetic on two numerals gives the value its definition computes by
Data-Iota, by machine arithmetic. So it adds no equation to the theory, only
a faster way to the same normal form, and Lean Consistency covers it as
equations derived from the other rules (#617):
`consistency-proof/Proofs/Numerals.lean` writes the numeral `n` as its chain,
`num k n`, and each of the seven definitions as the prelude writes it, with
the globals it calls written out, and derives by Beta, Data-Iota and
Cast-Refl that each applied to two numerals is convertible to the numeral or
boolean the machine gives (`add_num`, `sub_num`, `mul_num`, `lt_num`,
`eq_num`, `pred_num`, `isZero_num`). It also derives the other two shortcuts:
the equality of two numerals is `@Top` or `@Bottom` by their numbers
(`eqProp_num`, by Eq-Ctor), and a cast of a numeral is the numeral
(`cast_num`). The derivations need universes up to `@Type 2`, which the
recursors' motives over the prelude's `@Type 1` types use.
`arithmetic_on_numerals_agrees_with_the_definitions` in
`crates/kernel/src/check/tests.rs` still compares the Rust on small numerals,
where the definitions can be unfolded: that the code computes what the
theorem states is tested, as for every rule. A result past 2^64 is left to
the definition. Arithmetic with one side a variable, `n + 5000`, still builds
the chain of successors around `n`; conversion, Eq-Ctor and Cast-Ctor walk
such a chain in a loop that takes the steps their recursion took, so no
rule is added and the stack no longer bounds the chain (#617, Note
[Successor chains are walked, not recursed] in `crates/kernel/src/nbe.rs`).

Positivity-Branching admits a recursive field `(a: A) -> D params ys`, whose
induction hypothesis is `(a: A) -> P ys (f a)`, with any number of binders.
PLT25's model covers it, and so does the Lean model (#467): its family is the
least relation closed under the constructors, which `ω` stages would not
reach, and a set because every universe of the model is closed under
well-founded trees (`IsUniverse.w_mem` in
`consistency-proof/Proofs/Universes.lean`, which the hierarchy's universes
get from Lean's own inductive types). The recursor is the least relation
closed under the methods, a function on the family. Where the kernel's
Data-Iota passes `\a => D.elim ... (f a)` as the induction hypothesis into a
proposition, the model's passes `irr`; the two are convertible by
Proof-Irrelevance.

## Assumptions

| Assumption | Why it is believed | What would discharge it | Issue |
|---|---|---|---|
| Proofs need not be kept | every proof the evaluator drops was type-checked, and the published systems contain the proof terms the rules would build | keeping proof terms | #465 |
