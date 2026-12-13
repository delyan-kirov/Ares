import Proofs.Syntax

/-!
# Typing

The kernel's rules as one inductive judgment, for universes, Pi, Sigma,
`let`, propositions (`@Top`, `@Bottom`), equality, transport, cast (#494,
#495), inductive types (#496) and quotients (#497), over a signature of
declarations.

Each constructor carries the `Rule [X]` tag of the row of
`documentation/type-theory/LEDGER.md` it states, the convention the Rust kernel
uses. Where the kernel computes (equality and cast reduce by the heads of
their types), the rule here is a conversion `≡`; where it decides a level
question, the premise is about numbers.

`N` bounds the universes: `@Type l` is a term only when `l + 1 ≤ N`. The
consistency theorem is for each `N` (see `Proofs/Model.lean`).
-/

open Tm

/-- The judgment forms. -/
inductive Jdg where
  /-- `Γ` is a context. -/
  | wf (Γ : List Tm)
  /-- `Γ ⊢ t : A`. -/
  | ty (Γ : List Tm) (t A : Tm)
  /-- `Γ ⊢ t ≡ u : A`. -/
  | conv (Γ : List Tm) (t u A : Tm)
  /-- `ts` fit the telescope `Δ`, whose entries are over `pre` and the terms
  before them. -/
  | args (Γ : List Tm) (pre ts : List Tm) (Δ : List (Tm × Nat))

open Jdg

inductive Deriv (N : Nat) (sig : Sig) : Jdg → Prop where
  -- Contexts
  | wfNil : Deriv N sig (wf [])
  | wfCons {Γ A l} : Deriv N sig (ty Γ A (sort l)) → Deriv N sig (wf (A :: Γ))

  -- Typing
  | var {Γ i A} : Deriv N sig (wf Γ) → Γ[i]? = some A →
      Deriv N sig (ty Γ (var i) (rename (· + (i + 1)) A))
  -- Rule [Univ]
  | univ {Γ l} : Deriv N sig (wf Γ) → l + 1 ≤ N → Deriv N sig (ty Γ (sort l) (sort (l + 1)))
  -- Rule [Pi-Form]
  | piForm {Γ A B l l'} : Deriv N sig (ty Γ A (sort l)) → Deriv N sig (ty (A :: Γ) B (sort l')) →
      Deriv N sig (ty Γ (pi l l' A B) (sort (imax l l')))
  -- Rule [Fun]
  | lam {Γ A B t l l'} : l' ≠ 0 → Deriv N sig (ty Γ A (sort l)) →
      Deriv N sig (ty (A :: Γ) B (sort l')) → Deriv N sig (ty (A :: Γ) t B) →
      Deriv N sig (ty Γ (lam A t) (pi l l' A B))
  -- Rule [Fun]
  -- Rule [Proof-Witness]: a function into a proposition is a proof.
  | lamProof {Γ A B t l} : Deriv N sig (ty Γ A (sort l)) →
      Deriv N sig (ty (A :: Γ) B (sort 0)) → Deriv N sig (ty (A :: Γ) t B) →
      Deriv N sig (ty Γ irr (pi l 0 A B))
  -- Rule [App]
  | app {Γ f a A B l l'} : Deriv N sig (ty Γ f (pi l l' A B)) → Deriv N sig (ty Γ a A) →
      Deriv N sig (ty Γ (app f a) (inst B a))
  -- Rule [Sigma-Form]: a proposition, `&`, when both sides are
  | sigmaForm {Γ A B l l'} : Deriv N sig (ty Γ A (sort l)) → Deriv N sig (ty (A :: Γ) B (sort l')) →
      Deriv N sig (ty Γ (sigma l l' A B) (sort (max l l')))
  -- Rule [Sigma-Pair]
  | pair {Γ A B a b l l'} : ¬(l = 0 ∧ l' = 0) → Deriv N sig (ty Γ A (sort l)) →
      Deriv N sig (ty (A :: Γ) B (sort l')) → Deriv N sig (ty Γ a A) → Deriv N sig (ty Γ b (inst B a)) →
      Deriv N sig (ty Γ (pair a b) (sigma l l' A B))
  -- Rule [Sigma-Pair], for propositions
  | andIntro {Γ A B a b} : Deriv N sig (ty Γ A (sort 0)) → Deriv N sig (ty (A :: Γ) B (sort 0)) →
      Deriv N sig (ty Γ a A) → Deriv N sig (ty Γ b (inst B a)) → Deriv N sig (ty Γ irr (sigma 0 0 A B))
  -- Rule [Sigma-Pair], the projections
  | fst {Γ p A B l l'} : Deriv N sig (ty Γ p (sigma l l' A B)) → Deriv N sig (ty Γ (fst p) A)
  | snd {Γ p A B l l'} : Deriv N sig (ty Γ p (sigma l l' A B)) →
      Deriv N sig (ty Γ (snd p) (inst B (fst p)))
  -- Rule [Let]: the variable is transparent, so the body is checked with the
  -- value in its place
  | letIn {Γ A v t C l} : Deriv N sig (ty Γ A (sort l)) → Deriv N sig (ty Γ v A) →
      Deriv N sig (ty Γ (inst t v) C) → Deriv N sig (ty Γ (letIn A v t) C)
  -- Rule [Top]
  | top {Γ} : Deriv N sig (wf Γ) → Deriv N sig (ty Γ top (sort 0))
  | tt {Γ} : Deriv N sig (wf Γ) → Deriv N sig (ty Γ tt top)
  -- Rule [Bottom]
  | bot {Γ} : Deriv N sig (wf Γ) → Deriv N sig (ty Γ bot (sort 0))
  | absurd {Γ A p l} : Deriv N sig (ty Γ A (sort l)) → Deriv N sig (ty Γ p bot) →
      Deriv N sig (ty Γ (absurd A p) A)
  -- Rule [Eq-Form]: only at a type that is not a proposition
  | eqForm {Γ A a b l} : l ≠ 0 → Deriv N sig (ty Γ A (sort l)) → Deriv N sig (ty Γ a A) →
      Deriv N sig (ty Γ b A) → Deriv N sig (ty Γ (eq l A a b) (sort 0))
  -- Rule [Refl]
  | refl {Γ A a l} : l ≠ 0 → Deriv N sig (ty Γ A (sort l)) → Deriv N sig (ty Γ a A) →
      Deriv N sig (ty Γ irr (eq l A a a))
  -- Rule [Transport]: with the non-dependent motive the kernel takes
  | transport {Γ A t P p u e l} : l ≠ 0 → Deriv N sig (ty Γ A (sort l)) → Deriv N sig (ty Γ t A) →
      Deriv N sig (ty Γ P (pi l 1 A (sort 0))) → Deriv N sig (ty Γ p (app P t)) →
      Deriv N sig (ty Γ u A) → Deriv N sig (ty Γ e (eq l A t u)) → Deriv N sig (ty Γ irr (app P u))
  -- Rule [Cast]
  | cast {Γ A B e t l} : Deriv N sig (ty Γ A (sort l)) → Deriv N sig (ty Γ B (sort l)) →
      Deriv N sig (ty Γ e (eq (l + 1) (sort l) A B)) → Deriv N sig (ty Γ t A) →
      Deriv N sig (ty Γ (cast A B e t) B)
  -- Rule [Proof-Witness]
  | proof {Γ P t} : Deriv N sig (ty Γ P (sort 0)) → Deriv N sig (ty Γ t P) → Deriv N sig (ty Γ irr P)
  | conv {Γ t A B l} : Deriv N sig (ty Γ t A) → Deriv N sig (conv Γ A B (sort l)) → Deriv N sig (ty Γ t B)

  -- Telescopes
  | argsNil {Γ pre} : Deriv N sig (wf Γ) → Deriv N sig (args Γ pre [] [])
  | argsCons {Γ pre t ts A Δ} {l : Nat} : Deriv N sig (ty Γ (substL pre A) (sort l)) →
      Deriv N sig (ty Γ t (substL pre A)) → Deriv N sig (args Γ (pre ++ [t]) ts Δ) →
      Deriv N sig (args Γ pre (t :: ts) ((A, l) :: Δ))

  -- Inductive types, applied to all their arguments (a partial application
  -- is its eta-expansion, as the kernel's `curry` makes it). Member `i` of
  -- declaration `k` is `d`.
  -- Rule [Data-Form]
  | dataForm {Γ as} {k i : Nat} {B : Block} {d : Decl} : sig[k]? = some B → B[i]? = some d →
      Deriv N sig (args Γ [] as d.params) →
      Deriv N sig (ty Γ (apps (glob (.data k i)) as) (sort d.level))
  -- Rule [Data-Ctor]
  | ctor {Γ ps fs} {k i c : Nat} {B : Block} {d : Decl} {C : Ctor} : sig[k]? = some B → B[i]? = some d →
      d.ctors[c]? = some C →
      Deriv N sig (args Γ [] ps (d.params.take d.uniform)) →
      Deriv N sig (args Γ ps fs (C.tele k d)) →
      Deriv N sig (ty Γ (apps (glob (.ctor k i c)) (ps ++ fs))
        (apps (glob (.data k i)) (ps ++ C.result.map (substL (ps ++ fs)))))
  -- Rule [Data-Elim]
  -- Rule [Data-Mutual]: one motive per member, each at its own level, and the
  -- methods for every member's constructors
  | elim {Γ ps Ps Ms xs x} {k i : Nat} {ms : List Nat} {B : Block} {d : Decl} : sig[k]? = some B →
      B[i]? = some d → ps.length = d.uniform → Ps.length = B.length → Ms.length = B.ctors.length →
      ms.length = B.length →
      Deriv N sig (args Γ [] (ps ++ Ps ++ Ms ++ xs ++ [x]) (B.elimTele k i d ms)) →
      Deriv N sig (ty Γ (apps (glob (.elim k i ms)) (ps ++ Ps ++ Ms ++ xs ++ [x]))
        (apps (Ps.getD i irr) (xs ++ [x])))

  -- Quotients. A class carries its quotient's carrier and relation, as
  -- Lean's `Quot.mk` does: the kernel's `@qin a` is checked against a known
  -- quotient type, whose carrier and relation these are.
  -- Rule [Quot-Form]
  | quotForm {Γ A R} {l : Nat} : l ≠ 0 → Deriv N sig (ty Γ A (sort l)) →
      Deriv N sig (ty Γ R (Quot.relTy l A)) → Deriv N sig (ty Γ irr (Quot.reflTy l A R)) →
      Deriv N sig (ty Γ irr (Quot.symTy l A R)) → Deriv N sig (ty Γ irr (Quot.transTy l A R)) →
      Deriv N sig (ty Γ (quot l A R) (sort l))
  -- Rule [Quot-Intro]
  | qin {Γ A R a} {l : Nat} : Deriv N sig (ty Γ (quot l A R) (sort l)) → Deriv N sig (ty Γ a A) →
      Deriv N sig (ty Γ (qin A R a) (quot l A R))
  -- Rule [Quot-Elim], with the quotient's premises restated: its classes are
  -- classes of an equivalence
  | qelim {Γ A R P f q} {l m : Nat} : l ≠ 0 → Deriv N sig (ty Γ A (sort l)) →
      Deriv N sig (ty Γ R (Quot.relTy l A)) → Deriv N sig (ty Γ irr (Quot.reflTy l A R)) →
      Deriv N sig (ty Γ irr (Quot.symTy l A R)) → Deriv N sig (ty Γ irr (Quot.transTy l A R)) →
      Deriv N sig (ty Γ P (pi l (m + 1) (quot l A R) (sort m))) →
      Deriv N sig (ty Γ f (pi l m A (app (shift P) (qin (shift A) (shift R) (var 0))))) →
      Deriv N sig (ty Γ irr (Quot.respTy l m A R P f)) → Deriv N sig (ty Γ q (quot l A R)) →
      Deriv N sig (ty Γ (qelim m P f q) (app P q))

  -- Conversion: an equivalence
  | convRefl {Γ t A} : Deriv N sig (ty Γ t A) → Deriv N sig (conv Γ t t A)
  | convSymm {Γ t u A} : Deriv N sig (conv Γ t u A) → Deriv N sig (conv Γ u t A)
  | convTrans {Γ t u v A} : Deriv N sig (conv Γ t u A) → Deriv N sig (conv Γ u v A) →
      Deriv N sig (conv Γ t v A)
  | convType {Γ t u A B l} : Deriv N sig (conv Γ t u A) → Deriv N sig (conv Γ A B (sort l)) →
      Deriv N sig (conv Γ t u B)

  -- Conversion: congruence
  | piCong {Γ A A' B B' l l'} : Deriv N sig (conv Γ A A' (sort l)) →
      Deriv N sig (ty Γ A (sort l)) → Deriv N sig (conv (A :: Γ) B B' (sort l')) →
      Deriv N sig (conv Γ (pi l l' A B) (pi l l' A' B') (sort (imax l l')))
  | lamCong {Γ A A' B t t' l l'} : l' ≠ 0 → Deriv N sig (conv Γ A A' (sort l)) →
      Deriv N sig (ty Γ A (sort l)) → Deriv N sig (conv (A :: Γ) t t' B) →
      Deriv N sig (conv Γ (lam A t) (lam A' t') (pi l l' A B))
  | appCong {Γ f f' a a' A B l l'} : Deriv N sig (conv Γ f f' (pi l l' A B)) →
      Deriv N sig (conv Γ a a' A) → Deriv N sig (conv Γ (app f a) (app f' a') (inst B a))
  | sigmaCong {Γ A A' B B' l l'} : Deriv N sig (conv Γ A A' (sort l)) →
      Deriv N sig (ty Γ A (sort l)) → Deriv N sig (conv (A :: Γ) B B' (sort l')) →
      Deriv N sig (conv Γ (sigma l l' A B) (sigma l l' A' B') (sort (max l l')))
  | pairCong {Γ a a' b b' A B l l'} : Deriv N sig (conv Γ a a' A) →
      Deriv N sig (conv Γ b b' (inst B a)) → Deriv N sig (conv Γ (pair a b) (pair a' b') (sigma l l' A B))
  | fstCong {Γ p p' A B l l'} : Deriv N sig (conv Γ p p' (sigma l l' A B)) →
      Deriv N sig (conv Γ (fst p) (fst p') A)
  | sndCong {Γ p p' A B l l'} : Deriv N sig (conv Γ p p' (sigma l l' A B)) →
      Deriv N sig (conv Γ (snd p) (snd p') (inst B (fst p)))
  | letCong {Γ A A' v v' t t' B l} : Deriv N sig (conv Γ A A' (sort l)) → Deriv N sig (ty Γ v A) →
      Deriv N sig (conv Γ v v' A) → Deriv N sig (conv (A :: Γ) t t' B) →
      Deriv N sig (conv Γ (letIn A v t) (letIn A' v' t') (inst B v))
  | absurdCong {Γ A A' p p' l} : Deriv N sig (conv Γ A A' (sort l)) →
      Deriv N sig (conv Γ p p' bot) → Deriv N sig (conv Γ (absurd A p) (absurd A' p') A)
  | eqCong {Γ A A' a a' b b' l} : Deriv N sig (conv Γ A A' (sort l)) →
      Deriv N sig (conv Γ a a' A) → Deriv N sig (conv Γ b b' A) →
      Deriv N sig (conv Γ (eq l A a b) (eq l A' a' b') (sort 0))
  | quotCong {Γ A A' R R'} {l : Nat} : Deriv N sig (conv Γ A A' (sort l)) →
      Deriv N sig (conv Γ R R' (Quot.relTy l A)) →
      Deriv N sig (conv Γ (quot l A R) (quot l A' R') (sort l))
  | qinCong {Γ A A' R R' a a'} {l : Nat} : Deriv N sig (conv Γ A A' (sort l)) →
      Deriv N sig (conv Γ R R' (Quot.relTy l A)) → Deriv N sig (conv Γ a a' A) →
      Deriv N sig (conv Γ (qin A R a) (qin A' R' a') (quot l A R))
  | qelimCong {Γ P P' f f' q q' F Q} {m : Nat} : Deriv N sig (conv Γ f f' F) →
      Deriv N sig (conv Γ q q' Q) →
      Deriv N sig (conv Γ (qelim m P f q) (qelim m P' f' q') (app P q))
  | castCong {Γ A A' B B' e e' t t' l} : Deriv N sig (conv Γ A A' (sort l)) →
      Deriv N sig (conv Γ B B' (sort l)) → Deriv N sig (conv Γ e e' (eq (l + 1) (sort l) A B)) →
      Deriv N sig (conv Γ t t' A) → Deriv N sig (conv Γ (cast A B e t) (cast A' B' e' t') B)

  -- Conversion: computation
  -- Rule [Beta]
  | beta {Γ A B t a l l'} : l' ≠ 0 → Deriv N sig (ty Γ A (sort l)) →
      Deriv N sig (ty (A :: Γ) t B) → Deriv N sig (ty Γ a A) →
      Deriv N sig (conv Γ (app (lam A t) a) (inst t a) (inst B a))
  -- Rule [Eta-Pi]
  | etaPi {Γ f A B l l'} : l' ≠ 0 → Deriv N sig (ty Γ f (pi l l' A B)) →
      Deriv N sig (conv Γ f (lam A (app (shift f) (var 0))) (pi l l' A B))
  -- Rule [Sigma-Pair]: the projections of a pair
  | fstPair {Γ a b A B l l'} : Deriv N sig (ty Γ (pair a b) (sigma l l' A B)) →
      Deriv N sig (conv Γ (fst (pair a b)) a A)
  | sndPair {Γ a b A B l l'} : Deriv N sig (ty Γ (pair a b) (sigma l l' A B)) →
      Deriv N sig (conv Γ (snd (pair a b)) b (inst B a))
  -- Rule [Eta-Sigma]
  | etaSigma {Γ p q A B l l'} : ¬(l = 0 ∧ l' = 0) → Deriv N sig (ty Γ p (sigma l l' A B)) →
      Deriv N sig (ty Γ q (sigma l l' A B)) → Deriv N sig (conv Γ (fst p) (fst q) A) →
      Deriv N sig (conv Γ (snd p) (snd q) (inst B (fst p))) → Deriv N sig (conv Γ p q (sigma l l' A B))
  -- Rule [Let]
  | zeta {Γ A v t C} : Deriv N sig (ty Γ (letIn A v t) C) → Deriv N sig (conv Γ (letIn A v t) (inst t v) C)
  -- Rule [Proof-Irrelevance]
  | proofIrrelevance {Γ P p q} : Deriv N sig (ty Γ P (sort 0)) → Deriv N sig (ty Γ p P) →
      Deriv N sig (ty Γ q P) → Deriv N sig (conv Γ p q P)
  -- Rule [Eq-Fun]
  | eqFun {Γ A B f g l l'} : l' ≠ 0 → Deriv N sig (ty Γ A (sort l)) →
      Deriv N sig (ty (A :: Γ) B (sort l')) →
      Deriv N sig (ty Γ f (pi l l' A B)) → Deriv N sig (ty Γ g (pi l l' A B)) →
      Deriv N sig (conv Γ (eq (max l l') (pi l l' A B) f g)
        (pi l 0 A (eq l' B (app (shift f) (var 0)) (app (shift g) (var 0)))) (sort 0))
  -- Rule [Eq-Pair]
  | eqPair {Γ A B p q l l'} : ¬(l = 0 ∧ l' = 0) → Deriv N sig (ty Γ A (sort l)) →
      Deriv N sig (ty (A :: Γ) B (sort l')) → Deriv N sig (ty Γ p (sigma l l' A B)) →
      Deriv N sig (ty Γ q (sigma l l' A B)) →
      Deriv N sig (conv Γ (eq (max l l') (sigma l l' A B) p q)
        (and (eq l A (fst p) (fst q))
          (eq l' (inst B (fst q)) (cast (inst B (fst p)) (inst B (fst q)) irr (snd p)) (snd q)))
        (sort 0))
  -- Rule [Eq-Box]: the equality of two proofs, as Eq-Pair forms it
  | eqBox {Γ P a b} : Deriv N sig (ty Γ P (sort 0)) → Deriv N sig (ty Γ a P) → Deriv N sig (ty Γ b P) →
      Deriv N sig (conv Γ (eq 0 P a b) top (sort 0))
  -- Rule [Eq-Omega]
  | eqOmega {Γ P Q} : Deriv N sig (ty Γ P (sort 0)) → Deriv N sig (ty Γ Q (sort 0)) →
      Deriv N sig (conv Γ (eq 1 (sort 0) P Q) (and (imp P Q) (imp Q P)) (sort 0))
  -- Rule [Eq-Univ]
  | eqUniv {Γ j k} : Deriv N sig (ty Γ (sort j) (sort k)) →
      Deriv N sig (conv Γ (eq (k + 1) (sort k) (sort j) (sort j)) top (sort 0))
  -- Rule [Eq-Pi]
  | eqPi {Γ A A' B B' l l' k} : k ≠ 0 → l' ≠ 0 →
      Deriv N sig (ty Γ A (sort l)) → Deriv N sig (ty (A :: Γ) B (sort l')) →
      Deriv N sig (ty Γ A' (sort l)) → Deriv N sig (ty (A' :: Γ) B' (sort l')) →
      Deriv N sig (conv Γ (eq (k + 1) (sort k) (pi l l' A B) (pi l l' A' B'))
        (and (eq (l + 1) (sort l) A' A)
          (pi l 0 A' (eq (l' + 1) (sort l')
            (subst (under (cast (shift A') (shift A) irr (var 0))) B) B')))
        (sort 0))
  -- Rule [Eq-Sigma]
  | eqSigma {Γ A A' B B' l l' k} : k ≠ 0 → ¬(l = 0 ∧ l' = 0) →
      Deriv N sig (ty Γ A (sort l)) → Deriv N sig (ty (A :: Γ) B (sort l')) →
      Deriv N sig (ty Γ A' (sort l)) → Deriv N sig (ty (A' :: Γ) B' (sort l')) →
      Deriv N sig (conv Γ (eq (k + 1) (sort k) (sigma l l' A B) (sigma l l' A' B'))
        (and (eq (l + 1) (sort l) A A')
          (pi l 0 A (eq (l' + 1) (sort l') B
            (subst (under (cast (shift A) (shift A') irr (var 0))) B'))))
        (sort 0))
  -- Rule [Eq-Univ-Neq]
  | eqUnivNeq {Γ X Y k hx hy} : k ≠ 0 → Deriv N sig (ty Γ X (sort k)) → Deriv N sig (ty Γ Y (sort k)) →
      head X = some hx → head Y = some hy → hx ≠ hy →
      Deriv N sig (conv Γ (eq (k + 1) (sort k) X Y) bot (sort 0))
  -- Rule [Cast-Pi]
  | castPi {Γ A A' B B' e f l l' m m' k} : l' ≠ 0 → m' ≠ 0 →
      Deriv N sig (ty Γ A (sort l)) → Deriv N sig (ty (A :: Γ) B (sort l')) →
      Deriv N sig (ty Γ A' (sort m)) → Deriv N sig (ty (A' :: Γ) B' (sort m')) →
      Deriv N sig (ty Γ e (eq (k + 1) (sort k) (pi l l' A B) (pi m m' A' B'))) →
      Deriv N sig (ty Γ f (pi l l' A B)) →
      Deriv N sig (conv Γ (cast (pi l l' A B) (pi m m' A' B') e f)
        (lam A' (cast (subst (under (cast (shift A') (shift A) irr (var 0))) B) B' irr
          (app (shift f) (cast (shift A') (shift A) irr (var 0)))))
        (pi m m' A' B'))
  -- Rule [Cast-Sigma]
  | castSigma {Γ A A' B B' e p l l' m m' k} : ¬(l = 0 ∧ l' = 0) → ¬(m = 0 ∧ m' = 0) →
      Deriv N sig (ty Γ A (sort l)) → Deriv N sig (ty (A :: Γ) B (sort l')) →
      Deriv N sig (ty Γ A' (sort m)) → Deriv N sig (ty (A' :: Γ) B' (sort m')) →
      Deriv N sig (ty Γ e (eq (k + 1) (sort k) (sigma l l' A B) (sigma m m' A' B'))) →
      Deriv N sig (ty Γ p (sigma l l' A B)) →
      Deriv N sig (conv Γ (cast (sigma l l' A B) (sigma m m' A' B') e p)
        (pair (cast A A' irr (fst p))
          (cast (inst B (fst p)) (inst B' (cast A A' irr (fst p))) irr (snd p)))
        (sigma m m' A' B'))
  -- Rule [Data-Iota]: for an indexed family, the method's result is cast from
  -- the constructor's own indices to the value's; the method is the one for
  -- constructor `c` of member `i`, after the earlier members' methods
  | iota {Γ ps Ps Ms xs fs} {k i c : Nat} {ms : List Nat} {B : Block} {d : Decl} {C : Ctor} :
      sig[k]? = some B → B[i]? = some d → d.ctors[c]? = some C →
      ps.length = d.uniform → Ps.length = B.length → Ms.length = B.ctors.length → ms.length = B.length →
      Deriv N sig (args Γ ps fs (C.tele k d)) →
      Deriv N sig (args Γ [] (ps ++ Ps ++ Ms ++ xs ++ [apps (glob (.ctor k i c)) (ps ++ fs)])
        (B.elimTele k i d ms)) →
      Deriv N sig (conv Γ
        (apps (glob (.elim k i ms)) (ps ++ Ps ++ Ms ++ xs ++ [apps (glob (.ctor k i c)) (ps ++ fs)]))
        (Tm.cast (apps (Ps.getD i irr) (C.result.map (substL (ps ++ fs)) ++ [apps (glob (.ctor k i c)) (ps ++ fs)]))
          (apps (Ps.getD i irr) (xs ++ [apps (glob (.ctor k i c)) (ps ++ fs)])) irr
          (apps (Ms.getD (B.offset i + c) irr) (fs ++ Decl.ihArgs k ms ps Ps Ms fs C.fields 0)))
        (apps (Ps.getD i irr) (xs ++ [apps (glob (.ctor k i c)) (ps ++ fs)])))
  -- Rule [Data-Nested]: iota at a nested member `I Ds` is at `I`'s
  -- constructor, at the arguments `Ds`, with the member's method
  | iotaNest {Γ ps Ps Ms xs fs} {k i c : Nat} {ms : List Nat} {B : Block} {d : Decl} {M : Nest} {C : Ctor} :
      sig[k]? = some B → B[i]? = some d → d.nest = some M → d.ctors[c]? = some C →
      ps.length = d.uniform → Ps.length = B.length → Ms.length = B.ctors.length → ms.length = B.length →
      Deriv N sig (args Γ ps fs (C.tele k d)) →
      Deriv N sig (args Γ [] (ps ++ Ps ++ Ms ++ xs ++
          [apps (glob (.ctor M.data M.member c)) (M.args.map (substL ps) ++ fs)])
        (B.elimTele k i d ms)) →
      Deriv N sig (conv Γ
        (apps (glob (.elim k i ms)) (ps ++ Ps ++ Ms ++ xs ++
          [apps (glob (.ctor M.data M.member c)) (M.args.map (substL ps) ++ fs)]))
        (Tm.cast (apps (Ps.getD i irr) (C.result.map (substL (ps ++ fs)) ++
            [apps (glob (.ctor M.data M.member c)) (M.args.map (substL ps) ++ fs)]))
          (apps (Ps.getD i irr) (xs ++ [apps (glob (.ctor M.data M.member c)) (M.args.map (substL ps) ++ fs)])) irr
          (apps (Ms.getD (B.offset i + c) irr) (fs ++ Decl.ihArgs k ms ps Ps Ms fs C.fields 0)))
        (apps (Ps.getD i irr) (xs ++ [apps (glob (.ctor M.data M.member c)) (M.args.map (substL ps) ++ fs)])))
  -- Rule [Eq-Ctor]: different constructors
  | eqCtorNeq {Γ ps fs ps' fs' as} {k i c c' : Nat} {B : Block} {d : Decl} {C C' : Ctor} :
      sig[k]? = some B → B[i]? = some d → c ≠ c' →
      d.ctors[c]? = some C → d.ctors[c']? = some C' →
      Deriv N sig (args Γ [] ps (d.params.take d.uniform)) → Deriv N sig (args Γ ps fs (C.tele k d)) →
      Deriv N sig (args Γ [] ps' (d.params.take d.uniform)) →
      Deriv N sig (args Γ ps' fs' (C'.tele k d)) →
      Deriv N sig (conv Γ (eq d.level (apps (glob (.data k i)) as) (apps (glob (.ctor k i c)) (ps ++ fs))
        (apps (glob (.ctor k i c')) (ps' ++ fs'))) bot (sort 0))
  -- Rule [Eq-Ctor]: the same constructor
  | eqCtor {Γ ps fs ps' fs' as} {k i c : Nat} {B : Block} {d : Decl} {C : Ctor} :
      sig[k]? = some B → B[i]? = some d → d.ctors[c]? = some C →
      Deriv N sig (args Γ [] ps (d.params.take d.uniform)) → Deriv N sig (args Γ ps fs (C.tele k d)) →
      Deriv N sig (args Γ [] ps' (d.params.take d.uniform)) →
      Deriv N sig (args Γ ps' fs' (C.tele k d)) →
      Deriv N sig (conv Γ (eq d.level (apps (glob (.data k i)) as) (apps (glob (.ctor k i c)) (ps ++ fs))
        (apps (glob (.ctor k i c)) (ps' ++ fs'))) (andAll (d.eqFields k ps fs fs' C.fields 0)) (sort 0))
  -- Rule [Eq-Univ-Data]
  | eqUnivData {Γ} {k i : Nat} {B : Block} {d : Decl} : sig[k]? = some B → B[i]? = some d → d.params = [] →
      Deriv N sig (wf Γ) →
      Deriv N sig (conv Γ (eq (d.level + 1) (sort d.level) (glob (.data k i)) (glob (.data k i))) top
        (sort 0))
  -- Rule [Eq-Univ-Neq]: two inductive types, of two declarations or two
  -- members of one
  | eqDataNeq {Γ as as'} {k i k' i' l : Nat} {B B' : Block} {d d' : Decl} :
      sig[k]? = some B → B[i]? = some d → sig[k']? = some B' → B'[i']? = some d' → (k, i) ≠ (k', i') →
      Deriv N sig (args Γ [] as d.params) → Deriv N sig (args Γ [] as' d'.params) →
      Deriv N sig (conv Γ (eq (l + 1) (sort l) (apps (glob (.data k i)) as) (apps (glob (.data k' i')) as'))
        bot (sort 0))
  -- Rule [Eq-Univ-Neq]: an inductive type and another former, either way round
  | eqDataHead {Γ as Y h} {k i l : Nat} {B : Block} {d : Decl} : sig[k]? = some B → B[i]? = some d →
      Deriv N sig (args Γ [] as d.params) → head Y = some h →
      Deriv N sig (conv Γ (eq (l + 1) (sort l) (apps (glob (.data k i)) as) Y) bot (sort 0))
  | eqHeadData {Γ as Y h} {k i l : Nat} {B : Block} {d : Decl} : sig[k]? = some B → B[i]? = some d →
      Deriv N sig (args Γ [] as d.params) → head Y = some h →
      Deriv N sig (conv Γ (eq (l + 1) (sort l) Y (apps (glob (.data k i)) as)) bot (sort 0))
  -- Rule [Cast-Ctor]: into a constructor at the target's parameters, cast
  -- again from its own indices to the target's
  | castCtor {Γ ps fs as as' e} {k i c : Nat} {B : Block} {d : Decl} {C : Ctor} :
      sig[k]? = some B → B[i]? = some d → d.ctors[c]? = some C →
      Deriv N sig (args Γ [] ps (d.params.take d.uniform)) → Deriv N sig (args Γ ps fs (C.tele k d)) →
      Deriv N sig (args Γ [] as' d.params) →
      Deriv N sig (ty Γ e (eq (d.level + 1) (sort d.level) (apps (glob (.data k i)) as)
        (apps (glob (.data k i)) as'))) →
      Deriv N sig (conv Γ
        (Tm.cast (apps (glob (.data k i)) as) (apps (glob (.data k i)) as') e
          (apps (glob (.ctor k i c)) (ps ++ fs)))
        (Tm.cast (apps (glob (.data k i)) (as'.take d.uniform ++ C.result.map
            (substL (as'.take d.uniform ++ d.castFields k ps (as'.take d.uniform) fs C.fields 0 []))))
          (apps (glob (.data k i)) as') irr
          (apps (glob (.ctor k i c))
            (as'.take d.uniform ++ d.castFields k ps (as'.take d.uniform) fs C.fields 0 [])))
        (apps (glob (.data k i)) as'))
  -- Rule [Eq-Data-Stuck]: no rule reduces `D as ~ D as'`; the projections below
  -- are its only use
  -- Rule [Data-Eq-Projection]: `D as ~ D as'` makes field `j`'s types equal,
  -- after the fields before it, cast (which must fit at `as'`, for the
  -- statement to be well typed). Not for a field of a nested occurrence's
  -- type, whose code the label cannot record (Rule [Data-Nested])
  | dataProj {Γ as as' e bs} {k i c j : Nat} {B : Block} {d : Decl} {C : Ctor} {F : Field} :
      sig[k]? = some B → B[i]? = some d → d.ctors[c]? = some C →
      C.fields[j]? = some F → F.nested = false →
      Deriv N sig (args Γ [] as d.params) → Deriv N sig (args Γ [] as' d.params) →
      Deriv N sig (ty Γ e (eq (d.level + 1) (sort d.level) (apps (glob (.data k i)) as)
        (apps (glob (.data k i)) as'))) →
      Deriv N sig (args Γ (as.take d.uniform) bs ((C.tele k d).take j)) →
      Deriv N sig (args Γ (as'.take d.uniform)
        (d.castFields k (as.take d.uniform) (as'.take d.uniform) bs (C.fields.take j) 0 [])
        ((C.tele k d).take j)) →
      Deriv N sig (ty Γ irr (eq (F.level d.level + 1) (sort (F.level d.level))
        (substL (as.take d.uniform ++ bs) (F.ty k d.uniform d.level j))
        (substL (as'.take d.uniform ++ d.castFields k (as.take d.uniform) (as'.take d.uniform) bs
          (C.fields.take j) 0 []) (F.ty k d.uniform d.level j))))
  -- Rule [Quot-Beta]
  | quotBeta {Γ A R P f a} {l m : Nat} : Deriv N sig (ty Γ A (sort l)) →
      Deriv N sig (ty Γ R (Quot.relTy l A)) → Deriv N sig (ty Γ irr (Quot.reflTy l A R)) →
      Deriv N sig (ty Γ f (pi l m A (app (shift P) (qin (shift A) (shift R) (var 0))))) →
      Deriv N sig (ty Γ irr (Quot.respTy l m A R P f)) → Deriv N sig (ty Γ a A) →
      Deriv N sig (conv Γ (qelim m P f (qin A R a)) (app f a) (app P (qin A R a)))
  -- Rule [Eq-Quot-Class]: equality of classes is the relation
  | eqQuotClass {Γ A R a b} {l : Nat} : Deriv N sig (ty Γ A (sort l)) →
      Deriv N sig (ty Γ R (Quot.relTy l A)) → Deriv N sig (ty Γ irr (Quot.reflTy l A R)) →
      Deriv N sig (ty Γ irr (Quot.symTy l A R)) → Deriv N sig (ty Γ irr (Quot.transTy l A R)) →
      Deriv N sig (ty Γ a A) → Deriv N sig (ty Γ b A) →
      Deriv N sig (conv Γ (eq l (quot l A R) (qin A R a) (qin A R b)) (app (app R a) b) (sort 0))
  -- Rule [Eq-Quot]: the carriers are equal, and the relations, along the cast
  | eqQuot {Γ A R A' R'} {l : Nat} : Deriv N sig (ty Γ A (sort l)) →
      Deriv N sig (ty Γ R (Quot.relTy l A)) → Deriv N sig (ty Γ A' (sort l)) →
      Deriv N sig (ty Γ R' (Quot.relTy l A')) →
      Deriv N sig (conv Γ (eq (l + 1) (sort l) (quot l A R) (quot l A' R'))
        (and (eq (l + 1) (sort l) A A')
          (pi l 0 A (pi l 0 (shift A) (eq 1 (sort 0) (Quot.rel 2 R 1 0)
            (app (app (Quot.shiftN 2 R') (cast (Quot.shiftN 2 A) (Quot.shiftN 2 A') irr (var 1)))
              (cast (Quot.shiftN 2 A) (Quot.shiftN 2 A') irr (var 0)))))))
        (sort 0))
  -- Rule [Cast-Quot]: through the representative
  | castQuot {Γ A R A' R' e a} {l : Nat} :
      Deriv N sig (ty Γ e (eq (l + 1) (sort l) (quot l A R) (quot l A' R'))) → Deriv N sig (ty Γ a A) →
      Deriv N sig (conv Γ (cast (quot l A R) (quot l A' R') e (qin A R a))
        (qin A' R' (cast A A' irr a)) (quot l A' R'))
  -- Rule [Cast-Univ]
  | castUniv {Γ j e X l} : Deriv N sig (ty Γ (sort j) (sort l)) →
      Deriv N sig (ty Γ e (eq (l + 1) (sort l) (sort j) (sort j))) → Deriv N sig (ty Γ X (sort j)) →
      Deriv N sig (conv Γ (cast (sort j) (sort j) e X) X (sort j))
  -- Rule [Cast-Refl]
  | castRefl {Γ A e t l} : Deriv N sig (ty Γ A (sort l)) →
      Deriv N sig (ty Γ e (eq (l + 1) (sort l) A A)) → Deriv N sig (ty Γ t A) →
      Deriv N sig (conv Γ (cast A A e t) t A)

/-! ## Declarations

The premises of a declaration, over any reading `J` of the judgments: `J` is
derivability for the rules, and validity in the model for soundness. -/

/-- The telescope `Δ` is well formed after `Γ`. -/
def TeleOk (J : Jdg → Prop) : List Tm → List (Tm × Nat) → Prop
  | Γ, [] => J (.wf Γ)
  | Γ, (A, l) :: Δ => J (.ty Γ A (.sort l)) ∧ TeleOk J (A :: Γ) Δ

-- Rule [Positivity-Branching]: a recursive field is a member of the block at
-- its own parameters after binders whose types are no larger than the type's
-- universe
/-- A recursive field's binders `Δ` and indices `ys` are well formed in
context `Γ`, under `j` binders after the uniform parameters, for a field of
member `d`. -/
def BranchTyped (J : Jdg → Prop) (d : Decl) : List Tm → Nat → List (Tm × Nat) → List Tm → Prop
  | Γ, j, [], ys => J (.args Γ (paramVars d.uniform j) ys d.indices)
  | Γ, j, (A, l) :: Δ, ys => J (.ty Γ A (.sort l)) ∧ l ≤ d.level ∧ BranchTyped J d (A :: Γ) (j + 1) Δ ys

/-- The fields from number `j` on, of a member of block `B` in `@Type
d.level`, are well formed in context `Γ`, which holds the uniform parameters
and the fields before them. -/
def FieldsTyped (J : Jdg → Prop) (B : Block) (d : Decl) : List Tm → Nat → List Field → Prop
  | _, _, [] => True
  | Γ, j, .plain A l :: Fs => J (.ty Γ A (.sort l)) ∧ l ≤ d.level ∧ FieldsTyped J B d (A :: Γ) (j + 1) Fs
  | Γ, j, .recur p Δ ys hd :: Fs => (∃ dp, B[p]? = some dp ∧ hd = dp.key ∧ BranchTyped J dp Γ j Δ ys) ∧
      FieldsTyped J B d (.top :: Γ) (j + 1) Fs

/-- The parameters' context. -/
def Decl.paramCtx (d : Decl) : List Tm := ((d.params.take d.uniform).map Prod.fst).reverse

-- Rule [Data-Form]
-- Rule [Positivity-Restricted]: a field mentions the type only as a recursive
-- field, since its other terms name only earlier globals
/-- Member `d` of block `B` is well formed as a member of declaration number
`k`. -/
structure DeclWith (J : Jdg → Prop) (k : Nat) (B : Block) (d : Decl) : Prop where
  level_pos : 0 < d.level
  uniform_le : d.uniform ≤ d.params.length
  params : TeleOk J [] d.params
  fields : ∀ C ∈ d.ctors, FieldsTyped J B d d.paramCtx 0 C.fields
  result : ∀ C ∈ d.ctors, J (.args (fieldCtx d.paramCtx C.fields)
    (paramVars d.uniform C.fields.length) C.result d.indices)
  unused : ∀ C ∈ d.ctors, C.recursiveUnused
  inScope : d.scoped k

-- Rule [Data-Nested]: a nested occurrence `I Ds` is a member whose
-- constructors are `I`'s at `Ds`, `I` a declared type without indices, at the
-- block's universe
/-- Member `d` of block `B`, declaration `k` after the signature `sig`, is
the nested occurrence `N`: member `dI` of declaration `BI`, at its
arguments. The arguments are typed where each member of the block they
mention (`ats`, declared and without indices) is a variable of the block's
universe, bound after the uniform parameters, as the kernel checks a constructor's fields with the block's types
assumed. Each constructor's fields are `I`'s with the arguments for its
parameters. -/
structure NestWith (J : Jdg → Prop) (sig : Sig) (k : Nat) (B : Block) (d : Decl) (N : Nest)
    (BI : Block) (dI : Decl) : Prop where
  data_lt : N.data < k
  target : sig[N.data]? = some BI
  member : BI[N.member]? = some dI
  declared : dI.nest = none
  no_indices : dI.uniform = dI.params.length
  results : ∀ C ∈ dI.ctors, C.result = []
  own_indices : d.uniform = d.params.length
  level : dI.level = d.level
  args : ∃ (ats : List Nat) (Ds : List Tm),
    (∀ p ∈ ats, ∃ dp, B[p]? = some dp ∧ dp.nest = none ∧ dp.uniform = dp.params.length) ∧
    N.args = Ds.map (subst (atomSub k d.uniform ats)) ∧ (∀ D ∈ Ds, D.globsBelow k) ∧
    J (.args ((ats.map fun _ => sort d.level) ++ d.paramCtx) [] Ds dI.params)
  ctors_length : d.ctors.length = dI.ctors.length
  ctors : ∀ (c : Nat) (C C' : Ctor), dI.ctors[c]? = some C → d.ctors[c]? = some C' →
    C'.result = [] ∧ C'.fields.length = C.fields.length ∧
    ∀ (j : Nat) (F F' : Field), C.fields[j]? = some F → C'.fields[j]? = some F' →
      F'.ty k d.uniform d.level j = substLUnder j N.args (F.ty N.data dI.uniform dI.level j)

-- Rule [Data-Mutual]: the members share their uniform parameters and universe
/-- Block `B` is well formed as declaration number `k`, after the signature
`sig`. -/
structure BlockWith (J : Jdg → Prop) (sig : Sig) (k : Nat) (B : Block) : Prop where
  shared : ∀ d ∈ B, ∀ d' ∈ B, d.uniform = d'.uniform ∧ d.level = d'.level ∧
    d.params.take d.uniform = d'.params.take d'.uniform
  decls : ∀ d ∈ B, DeclWith J k B d
  nested : ∀ d ∈ B, ∀ N, d.nest = some N → ∃ BI dI, NestWith J sig k B d N BI dI

theorem BlockWith.uniform_eq {J : Jdg → Prop} {sig : Sig} {k : Nat} {B : Block} (BW : BlockWith J sig k B) {d d' : Decl}
    (hd : d ∈ B) (hd' : d' ∈ B) : d'.uniform = d.uniform := (BW.shared d' hd' d hd).1

theorem BlockWith.level_eq {J : Jdg → Prop} {sig : Sig} {k : Nat} {B : Block} (BW : BlockWith J sig k B) {d d' : Decl}
    (hd : d ∈ B) (hd' : d' ∈ B) : d'.level = d.level := (BW.shared d' hd' d hd).2.1

theorem BlockWith.params_eq {J : Jdg → Prop} {sig : Sig} {k : Nat} {B : Block} (BW : BlockWith J sig k B) {d d' : Decl}
    (hd : d ∈ B) (hd' : d' ∈ B) : d'.params.take d'.uniform = d.params.take d.uniform :=
  (BW.shared d' hd' d hd).2.2

theorem TeleOk.map {J J' : Jdg → Prop} (h : ∀ j, J j → J' j) :
    {Γ : List Tm} → {Δ : List (Tm × Nat)} → TeleOk J Γ Δ → TeleOk J' Γ Δ
  | _, [], t => h _ t
  | _, _ :: _, ⟨t, ts⟩ => ⟨h _ t, TeleOk.map h ts⟩

theorem FieldsTyped.append {J : Jdg → Prop} {B : Block} {d : Decl} :
    {Γ : List Tm} → {i : Nat} → {Fs R : List Field} → FieldsTyped J B d Γ i (Fs ++ R) →
    FieldsTyped J B d Γ i Fs ∧ FieldsTyped J B d (fieldCtx Γ Fs) (i + Fs.length) R
  | _, _, [], _, h => ⟨trivial, by simpa [fieldCtx] using h⟩
  | _, _, .plain _ _ :: _, _, ⟨t, hl, h⟩ =>
    let ih := FieldsTyped.append h
    ⟨⟨t, hl, ih.1⟩, by simpa [fieldCtx, Nat.add_assoc, Nat.add_comm 1] using ih.2⟩
  | _, _, .recur _ _ _ _ :: _, _, ⟨t, h⟩ =>
    let ih := FieldsTyped.append h
    ⟨⟨t, ih.1⟩, by simpa [fieldCtx, Nat.add_assoc, Nat.add_comm 1] using ih.2⟩

/-- A recursive field carries its target's key. -/
theorem FieldsTyped.head_key {J : Jdg → Prop} {B : Block} {d : Decl} :
    {Γ : List Tm} → {i : Nat} → {Fs : List Field} → FieldsTyped J B d Γ i Fs →
    ∀ p Δ ys hh, Field.recur p Δ ys hh ∈ Fs → ∃ dp, B[p]? = some dp ∧ hh = dp.key
  | _, _, [], _, _, _, _, _, h => absurd h List.not_mem_nil
  | _, _, .plain _ _ :: _, ⟨_, _, ts⟩, p, Δ, ys, hh, h => by
    rcases List.mem_cons.1 h with e | h
    · cases e
    · exact ts.head_key p Δ ys hh h
  | _, _, .recur _ _ _ _ :: _, ⟨⟨dp, hp, h0, _⟩, ts⟩, p, Δ, ys, hh, h => by
    rcases List.mem_cons.1 h with e | h
    · cases e; exact ⟨dp, hp, h0⟩
    · exact ts.head_key p Δ ys hh h

theorem BranchTyped.map {J J' : Jdg → Prop} {d : Decl} (h : ∀ j, J j → J' j) :
    {Γ : List Tm} → {i : Nat} → {Δ : List (Tm × Nat)} → {ys : List Tm} →
    BranchTyped J d Γ i Δ ys → BranchTyped J' d Γ i Δ ys
  | _, _, [], _, t => h _ t
  | _, _, (_, _) :: _, _, ⟨t, hl, ts⟩ => ⟨h _ t, hl, BranchTyped.map h ts⟩

theorem FieldsTyped.map {J J' : Jdg → Prop} {B : Block} {d : Decl} (h : ∀ j, J j → J' j) :
    {Γ : List Tm} → {i : Nat} → {Fs : List Field} → FieldsTyped J B d Γ i Fs → FieldsTyped J' B d Γ i Fs
  | _, _, [], t => t
  | _, _, .plain _ _ :: _, ⟨t, hl, ts⟩ => ⟨h _ t, hl, FieldsTyped.map h ts⟩
  | _, _, .recur _ _ _ _ :: _, ⟨⟨dp, hp, hh, t⟩, ts⟩ => ⟨⟨dp, hp, hh, t.map h⟩, FieldsTyped.map h ts⟩

theorem DeclWith.map {J J' : Jdg → Prop} {k : Nat} {B : Block} {d : Decl} (h : ∀ j, J j → J' j)
    (w : DeclWith J k B d) : DeclWith J' k B d :=
  ⟨w.level_pos, w.uniform_le, w.params.map h, fun C hC => (w.fields C hC).map h,
   fun C hC => h _ (w.result C hC), w.unused, w.inScope⟩

theorem NestWith.map {J J' : Jdg → Prop} {sig : Sig} {k : Nat} {B : Block} {d : Decl} {N : Nest}
    {BI : Block} {dI : Decl} (h : ∀ j, J j → J' j) (w : NestWith J sig k B d N BI dI) :
    NestWith J' sig k B d N BI dI :=
  { w with args := let ⟨ats, Ds, h1, h2, h3, h4⟩ := w.args; ⟨ats, Ds, h1, h2, h3, h _ h4⟩ }

theorem BlockWith.map {J J' : Jdg → Prop} {sig : Sig} {k : Nat} {B : Block} (h : ∀ j, J j → J' j)
    (w : BlockWith J sig k B) : BlockWith J' sig k B :=
  ⟨w.shared, fun d hd => (w.decls d hd).map h,
    fun d hd N hN => let ⟨BI, dI, hw⟩ := w.nested d hd N hN; ⟨BI, dI, hw.map h⟩⟩

/-- Block `B` is well formed as the next declaration after `sig`. -/
abbrev BlockOk (N : Nat) (sig : Sig) (B : Block) : Prop := BlockWith (Deriv N sig) sig sig.length B

/-- Every declaration is well formed after the ones before it. -/
inductive SigOk (N : Nat) : Sig → Prop where
  | nil : SigOk N []
  | snoc {sig : Sig} {B : Block} : SigOk N sig → BlockOk N sig B → SigOk N (sig ++ [B])
