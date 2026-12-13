import Proofs.Universes

/-!
# Inductive families in sets

The set-theoretic meaning of one inductive declaration, independent of the
syntax (#496). A declaration is read through its uniform parameters `a`: each
constructor is a list of fields, each field either a type computed from `a`
and the fields before it, or a recursive occurrence of the family at indices
computed the same way, after binders `(b₁: B₁) -> ... -> (bₙ: Bₙ) ->` whose
types are computed the same way too (Rule [Positivity-Branching]; a whole
field when `n = 0`). The family occurs only there, at its own uniform
parameters. A constructor's result states its indices. The fields after a
recursive field see it as `∅`: no term of the kernel's declaration mentions
it.

* A mutual block is one family whose indices start with the member's
  number (`Proofs/Signature.lean`): its constructors are every member's, and a
  recursive field records the member it is, whose motive's level its
  induction hypothesis reads.
* A constructor records its member and the tag its values carry, which need
  not be its place in the family: a nested occurrence's constructors are an
  earlier type's, with that type's tags (Rule [Data-Nested]). One value may
  then be in two members, so the recursor is a relation at a member, and a
  constructor is found from its member and tag (`Tagged`).
* The family is the least relation closed under the constructors, defined
  impredicatively (`Member`). A branching field takes a value at each element
  of its binders' types, so the family is not reached in `ω` stages.
* Its elements form a set because a Grothendieck universe holding the field
  and binder types holds a set closed under the constructors: its closure
  under well-founded trees (`IsUniverse.w_mem`), with a value's shape its
  constructor and fields with the recursive ones `∅`, and its positions the
  recursive fields at fitting binders (`exists_bound`).
* The **label** of the family at `a` records each field's type as a function
  of the fields before it; at a recursive field, each binder's type and, at
  fitting binders, the family's elements at its indices. This is PLT25's
  label (Section 6.2) without its stream: the uniform parameters never change
  in a recursive occurrence, so one level suffices. Equal labels give the
  projections of Data-Eq-Projection, and the label never stores the
  parameters themselves, which may be too large for the universe (Note
  [Equality of two instances of one inductive type is stuck]).
* The recursor is the least relation closed under the methods, which is a
  function on the family (`recRel_unique`). The induction hypothesis of a
  branching field is the curried function of the recursor's results on its
  values, or, for a motive into the propositions, the proof `∅`.

Environments are lists, the newest value first, as de Bruijn indices count.
-/

universe u

namespace ZFSet

/-! ## Tuples and finite unions -/

def tuple : List ZFSet.{u} → ZFSet.{u}
  | [] => empty
  | x :: xs => pair x (tuple xs)

theorem tuple_inj : {xs ys : List ZFSet.{u}} → tuple xs = tuple ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.symm pair_ne_empty
  | _ :: _, [], h => absurd h pair_ne_empty
  | _ :: _, _ :: _, h => by
    let ⟨e₁, e₂⟩ := pair_inj h
    rw [e₁, tuple_inj e₂]

noncomputable def untuple : Nat → ZFSet.{u} → List ZFSet.{u}
  | 0, _ => []
  | n + 1, t => fst t :: untuple n (snd t)

theorem untuple_tuple : (xs : List ZFSet.{u}) → untuple xs.length (tuple xs) = xs
  | [] => rfl
  | x :: xs => by
    simp only [List.length_cons, untuple, tuple, fst_pair, snd_pair, untuple_tuple xs]

theorem IsUniverse.tuple_mem {G : ZFSet.{u}} (hG : IsUniverse G) :
    (xs : List ZFSet.{u}) → (∀ x ∈ xs, x ∈ₛ G) → tuple xs ∈ₛ G
  | [], _ => hG.empty_mem
  | x :: xs, h => hG.pair_mem (h x List.mem_cons_self)
      (hG.tuple_mem xs fun y hy => h y (List.mem_cons_of_mem _ hy))

noncomputable def union (a b : ZFSet.{u}) : ZFSet.{u} := sUnion (upair a b)

theorem mem_union {a b z : ZFSet.{u}} : z ∈ₛ union a b ↔ z ∈ₛ a ∨ z ∈ₛ b := by
  rw [union, mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    rcases mem_upair.1 hy with e | e <;> subst e
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (h | h)
    · exact ⟨a, mem_upair.2 (Or.inl rfl), h⟩
    · exact ⟨b, mem_upair.2 (Or.inr rfl), h⟩

noncomputable def unions : List ZFSet.{u} → ZFSet.{u}
  | [] => empty
  | x :: xs => union x (unions xs)

theorem mem_unions {z : ZFSet.{u}} : {xs : List ZFSet.{u}} → (z ∈ₛ unions xs ↔ ∃ x ∈ xs, z ∈ₛ x)
  | [] => ⟨fun h => absurd h (not_mem_empty _), fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | x :: xs => by
    rw [unions, mem_union, mem_unions]
    constructor
    · rintro (h | ⟨y, hy, h⟩)
      · exact ⟨x, List.mem_cons_self, h⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, h⟩
    · rintro ⟨y, hy, h⟩
      rcases List.mem_cons.1 hy with e | hy
      · exact Or.inl (e ▸ h)
      · exact Or.inr ⟨y, hy, h⟩

theorem IsUniverse.unions_mem {G : ZFSet.{u}} (hG : IsUniverse G) :
    (xs : List ZFSet.{u}) → (∀ x ∈ xs, x ∈ₛ G) → unions xs ∈ₛ G
  | [], _ => hG.empty_mem
  | x :: xs, h => hG.sUnion_mem (hG.upair_mem _ _ (h x List.mem_cons_self)
      (hG.unions_mem xs fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Equal graphs agree on the first one's domain. -/
theorem lam_eq_app {D D' : ZFSet.{u}} {F F' : ZFSet.{u} → ZFSet.{u}} (h : lam D F = lam D' F')
    {t : ZFSet.{u}} (ht : t ∈ₛ D) : F t = F' t := by
  have : pair t (F t) ∈ₛ lam D' F' := h ▸ mem_lam.2 ⟨t, ht, rfl⟩
  let ⟨_, _, e⟩ := mem_lam.1 this
  let ⟨e₁, e₂⟩ := pair_inj e
  subst e₁
  exact e₂

/-! ## Curried functions -/

/-- `f` applied to each argument in turn. -/
noncomputable def apps (f : ZFSet.{u}) (xs : List ZFSet.{u}) : ZFSet.{u} := xs.foldl app f

theorem apps_nil (f : ZFSet.{u}) : apps f [] = f := rfl

theorem apps_cons (f x : ZFSet.{u}) (xs : List ZFSet.{u}) : apps f (x :: xs) = apps (app f x) xs :=
  rfl

theorem apps_append (f : ZFSet.{u}) (xs ys : List ZFSet.{u}) :
    apps f (xs ++ ys) = apps (apps f xs) ys := List.foldl_append

/-- A function of `n` arguments, each from `D`, curried. -/
noncomputable def curry (D : ZFSet.{u}) : Nat → (List ZFSet.{u} → ZFSet.{u}) → ZFSet.{u}
  | 0, F => F []
  | n + 1, F => lam D fun x => curry D n fun xs => F (x :: xs)

theorem apps_curry (D : ZFSet.{u}) : (xs : List ZFSet.{u}) → (∀ x ∈ xs, x ∈ₛ D) →
    (F : List ZFSet.{u} → ZFSet.{u}) → apps (curry D xs.length F) xs = F xs
  | [], _, _ => rfl
  | x :: xs, h, F => by
    show apps (app (lam D _) x) xs = _
    rw [app_lam (h x List.mem_cons_self)]
    exact apps_curry D xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

end ZFSet

namespace Family

open ZFSet

/-! ## Declarations -/

/-- A field of a constructor, given the environment of the uniform parameters
and the fields before it. -/
inductive SField where
  /-- A field of the type this code stands for, of sort `l`. -/
  | plain (A : List ZFSet.{u} → ZFSet.{u}) (l : Nat)
  /-- The family itself at member `i` and these indices after it, after the
  branching binders `Δ`: each a type given the binders before it, newest
  first, then the environment. A whole recursive field when `Δ` is empty. -/
  | recur (i : Nat) (Δ : List (List ZFSet.{u} → ZFSet.{u})) (ys : List ZFSet.{u} → List ZFSet.{u})

/-- A constructor of member `member`, whose values carry the number `tag`.
The tag need not be the constructor's place in the family: a nested
occurrence's constructors are an earlier type's, with its tags (Rule
[Data-Nested]). Two constructors of one member have different tags
(`Tagged`). -/
structure SCtor where
  member : Nat
  tag : Nat
  fields : List SField.{u}
  /-- The indices of the constructor's result after the member, given all
  its fields. -/
  result : List ZFSet.{u} → List ZFSet.{u}

/-- The family's indices for member `i` at indices `ys` after it. -/
def idxs (i : Nat) (ys : List ZFSet.{u} → List ZFSet.{u}) (E : List ZFSet.{u}) : List ZFSet.{u} :=
  nat i :: ys E

@[simp] theorem idxs_eq (i : Nat) (ys : List ZFSet.{u} → List ZFSet.{u}) (E : List ZFSet.{u}) :
    idxs i ys E = nat i :: ys E := rfl

/-- The member indices `xs` are at. -/
noncomputable def memberOf (xs : List ZFSet.{u}) : Nat := natOf (xs.headD empty)

@[simp] theorem memberOf_cons (i : Nat) (xs : List ZFSet.{u}) : memberOf (nat i :: xs) = i := by
  simp [memberOf, natOf_nat]

@[simp] theorem memberOf_idxs (i : Nat) (ys : List ZFSet.{u} → List ZFSet.{u}) (E : List ZFSet.{u}) :
    memberOf (idxs i ys E) = i := memberOf_cons i (ys E)

/-- No two constructors of one member share a tag. -/
def Tagged (cs : List SCtor.{u}) : Prop :=
  ∀ (q q' : Nat) (C C' : SCtor.{u}), cs[q]? = some C → cs[q']? = some C' → C.member = C'.member →
    C.tag = C'.tag → q = q'

/-! ## Branching binders -/

/-- `bs` fit the binders `Δ` after the environment `E`. -/
def BranchFit : List (List ZFSet.{u} → ZFSet.{u}) → List ZFSet.{u} → List ZFSet.{u} → Prop
  | [], _, [] => True
  | A :: Δ, E, b :: bs => b ∈ₛ El (A E) ∧ BranchFit Δ (b :: E) bs
  | _, _, _ => False

theorem BranchFit.length : {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E bs : List ZFSet.{u}} →
    BranchFit Δ E bs → bs.length = Δ.length
  | [], _, [], _ => rfl
  | _ :: _, _, _ :: _, ⟨_, h⟩ => congrArg (· + 1) h.length

/-- `x` is a function of the binders `Δ`, curried, whose value at fitting
binders `bs` satisfies `L` in the environment they extend. -/
def Fun : List (List ZFSet.{u} → ZFSet.{u}) → List ZFSet.{u} → (List ZFSet.{u} → ZFSet.{u} → Prop) →
    ZFSet.{u} → Prop
  | [], E, L, x => L E x
  | A :: Δ, E, L, x => x = lam (El (A E)) (app x) ∧ ∀ b, b ∈ₛ El (A E) → Fun Δ (b :: E) L (app x b)

theorem Fun.mono {L L' : List ZFSet.{u} → ZFSet.{u} → Prop} (h : ∀ E x, L E x → L' E x) :
    {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E : List ZFSet.{u}} → {x : ZFSet.{u}} →
    Fun Δ E L x → Fun Δ E L' x
  | [], _, _, hx => h _ _ hx
  | _ :: _, _, _, ⟨e, hx⟩ => ⟨e, fun b hb => Fun.mono h (hx b hb)⟩

theorem Fun.and {L L' : List ZFSet.{u} → ZFSet.{u} → Prop} :
    {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E : List ZFSet.{u}} → {x : ZFSet.{u}} →
    Fun Δ E L x → Fun Δ E L' x → Fun Δ E (fun E x => L E x ∧ L' E x) x
  | [], _, _, hx, hx' => ⟨hx, hx'⟩
  | _ :: _, _, _, ⟨e, hx⟩, ⟨_, hx'⟩ => ⟨e, fun b hb => Fun.and (hx b hb) (hx' b hb)⟩

/-- A function's value at fitting binders. -/
theorem Fun.leaf {L : List ZFSet.{u} → ZFSet.{u} → Prop} :
    {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E bs : List ZFSet.{u}} → {x : ZFSet.{u}} →
    Fun Δ E L x → BranchFit Δ E bs → L (bs.reverse ++ E) (apps x bs)
  | [], _, [], _, hx, _ => hx
  | _ :: _, _, b :: _, _, ⟨_, hx⟩, ⟨hb, hbs⟩ => by
    have := Fun.leaf (hx b hb) hbs
    simpa [apps_cons] using this

/-- What holds at every fitting value of a function holds of it. -/
theorem Fun.mono_fit {L L' : List ZFSet.{u} → ZFSet.{u} → Prop} :
    {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E : List ZFSet.{u}} → {x : ZFSet.{u}} →
    (∀ bs y, BranchFit Δ E bs → L (bs.reverse ++ E) y → L' (bs.reverse ++ E) y) →
    Fun Δ E L x → Fun Δ E L' x
  | [], _, x, h, hx => h [] x trivial hx
  | _ :: _, _, _, h, ⟨e, hx⟩ => ⟨e, fun b hb => Fun.mono_fit (fun bs y hbs hy => by
      simpa using h (b :: bs) y ⟨hb, hbs⟩ (by simpa using hy)) (hx b hb)⟩

/-- `x` is a function of the binders `Δ` whose values at fitting binders are
related by `R` to the indices `ys` there. -/
def Fits (R : List ZFSet.{u} → ZFSet.{u} → Prop) (ys : List ZFSet.{u} → List ZFSet.{u})
    (Δ : List (List ZFSet.{u} → ZFSet.{u})) (E : List ZFSet.{u}) (x : ZFSet.{u}) : Prop :=
  Fun Δ E (fun E x => R (ys E) x) x

theorem Fits.mono {R R' : List ZFSet.{u} → ZFSet.{u} → Prop} (h : ∀ ys x, R ys x → R' ys x)
    {ys : List ZFSet.{u} → List ZFSet.{u}} {Δ : List (List ZFSet.{u} → ZFSet.{u})} {E : List ZFSet.{u}}
    {x : ZFSet.{u}} (hx : Fits R ys Δ E x) : Fits R' ys Δ E x :=
  Fun.mono (fun _ _ => h _ _) hx

theorem Fits.and {R R' : List ZFSet.{u} → ZFSet.{u} → Prop} {ys : List ZFSet.{u} → List ZFSet.{u}}
    {Δ : List (List ZFSet.{u} → ZFSet.{u})} {E : List ZFSet.{u}} {x : ZFSet.{u}}
    (hx : Fits R ys Δ E x) (hx' : Fits R' ys Δ E x) : Fits (fun ys x => R ys x ∧ R' ys x) ys Δ E x :=
  Fun.and hx hx'

theorem Fits.leaf {R : List ZFSet.{u} → ZFSet.{u} → Prop} {ys : List ZFSet.{u} → List ZFSet.{u}}
    {Δ : List (List ZFSet.{u} → ZFSet.{u})} {E bs : List ZFSet.{u}} {x : ZFSet.{u}}
    (hx : Fits R ys Δ E x) (hbs : BranchFit Δ E bs) : R (ys (bs.reverse ++ E)) (apps x bs) :=
  Fun.leaf hx hbs

/-- A curried function of the binders `Δ`. -/
noncomputable def lamsS : List (List ZFSet.{u} → ZFSet.{u}) → List ZFSet.{u} →
    (List ZFSet.{u} → ZFSet.{u}) → ZFSet.{u}
  | [], _, G => G []
  | A :: Δ, E, G => lam (El (A E)) fun b => lamsS Δ (b :: E) fun bs => G (b :: bs)

theorem lamsS_congr : {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E : List ZFSet.{u}} →
    {G G' : List ZFSet.{u} → ZFSet.{u}} → (∀ bs, BranchFit Δ E bs → G bs = G' bs) →
    lamsS Δ E G = lamsS Δ E G'
  | [], _, _, _, h => h [] trivial
  | _ :: _, _, _, _, h => lam_congr fun b hb => lamsS_congr fun bs hbs => h (b :: bs) ⟨hb, hbs⟩

theorem apps_lamsS : {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E bs : List ZFSet.{u}} →
    {G : List ZFSet.{u} → ZFSet.{u}} → BranchFit Δ E bs → apps (lamsS Δ E G) bs = G bs
  | [], _, [], _, _ => rfl
  | _ :: _, _, b :: _, _, ⟨hb, hbs⟩ => by
    rw [lamsS, apps_cons, app_lam hb]
    exact apps_lamsS hbs

/-- A function is the curried function of its values. -/
theorem lamsS_apps {L : List ZFSet.{u} → ZFSet.{u} → Prop} :
    {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E : List ZFSet.{u}} → {x : ZFSet.{u}} →
    Fun Δ E L x → lamsS Δ E (apps x) = x
  | [], _, _, _ => rfl
  | _ :: _, _, x, ⟨e, hx⟩ => by
    rw [lamsS]
    conv => rhs; rw [e]
    exact lam_congr fun b hb => lamsS_apps (x := app x b) (hx b hb)

/-- A curried function is a function of the binders. -/
theorem fun_lamsS {L : List ZFSet.{u} → ZFSet.{u} → Prop} :
    {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E : List ZFSet.{u}} → {G : List ZFSet.{u} → ZFSet.{u}} →
    (∀ bs, BranchFit Δ E bs → L (bs.reverse ++ E) (G bs)) → Fun Δ E L (lamsS Δ E G)
  | [], _, _, h => h [] trivial
  | A :: Δ, E, G, h => by
    refine ⟨lam_congr fun b hb => (app_lam (F := fun b => lamsS Δ (b :: E) fun bs => G (b :: bs)) hb).symm,
      fun b hb => ?_⟩
    rw [lamsS, app_lam hb]
    exact fun_lamsS fun bs hbs => by simpa using h (b :: bs) ⟨hb, hbs⟩

/-- The tuples of binders that fit. -/
noncomputable def branches : List (List ZFSet.{u} → ZFSet.{u}) → List ZFSet.{u} → ZFSet.{u}
  | [], _ => singleton empty
  | A :: Δ, E => sUnion (image (fun b => image (fun t => pair b t) (branches Δ (b :: E))) (El (A E)))

theorem mem_branches : {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E : List ZFSet.{u}} → {t : ZFSet.{u}} →
    (t ∈ₛ branches Δ E ↔ ∃ bs, t = tuple bs ∧ BranchFit Δ E bs)
  | [], E, t => by
    rw [branches, mem_singleton]
    exact ⟨fun h => ⟨[], h, trivial⟩, fun ⟨bs, e, h⟩ => by
      cases bs with
      | nil => exact e
      | cons _ _ => exact h.elim⟩
  | A :: Δ, E, t => by
    rw [branches, mem_sUnion]
    constructor
    · rintro ⟨s, hs, ht⟩
      let ⟨b, hb, e⟩ := mem_image.1 hs
      subst e
      let ⟨t', ht', e⟩ := mem_image.1 ht
      subst e
      let ⟨bs, e, hbs⟩ := mem_branches.1 ht'
      subst e
      exact ⟨b :: bs, rfl, hb, hbs⟩
    · rintro ⟨bs, rfl, h⟩
      cases bs with
      | nil => exact h.elim
      | cons b bs =>
        exact ⟨_, mem_image.2 ⟨b, h.1, rfl⟩, mem_image.2 ⟨tuple bs, mem_branches.2 ⟨bs, rfl, h.2⟩, rfl⟩⟩

/-- Two telescopes whose binders' types agree along every fitting prefix. -/
def TeleEq : List (List ZFSet.{u} → ZFSet.{u}) → List ZFSet.{u} → List (List ZFSet.{u} → ZFSet.{u}) →
    List ZFSet.{u} → Prop
  | [], _, [], _ => True
  | A :: Δ, X, A' :: Δ', X' => A X = A' X' ∧ ∀ b, b ∈ₛ El (A X) → TeleEq Δ (b :: X) Δ' (b :: X')
  | _, _, _, _ => False

theorem TeleEq.fit : {Δ Δ' : List (List ZFSet.{u} → ZFSet.{u})} → {X X' bs : List ZFSet.{u}} →
    TeleEq Δ X Δ' X' → (BranchFit Δ X bs ↔ BranchFit Δ' X' bs)
  | [], [], _, _, [], _ => Iff.rfl
  | [], [], _, _, _ :: _, _ => Iff.rfl
  | _ :: _, _ :: _, _, _, [], _ => Iff.rfl
  | _ :: _, _ :: _, _, _, b :: _, ⟨e, h⟩ =>
    ⟨fun ⟨hb, hbs⟩ => ⟨e ▸ hb, (TeleEq.fit (h b hb)).1 hbs⟩,
     fun ⟨hb, hbs⟩ => ⟨e ▸ hb, (TeleEq.fit (h b (e ▸ hb))).2 hbs⟩⟩

theorem TeleEq.lamsS_eq : {Δ Δ' : List (List ZFSet.{u} → ZFSet.{u})} → {X X' : List ZFSet.{u}} →
    {G G' : List ZFSet.{u} → ZFSet.{u}} → TeleEq Δ X Δ' X' → (∀ bs, BranchFit Δ' X' bs → G bs = G' bs) →
    lamsS Δ X G = lamsS Δ' X' G'
  | [], [], _, _, _, _, _, h => h [] trivial
  | _ :: _, _ :: _, _, _, _, _, ⟨e, h⟩, hG => by
    simp only [lamsS]
    rw [← e]
    exact lam_congr fun b hb => TeleEq.lamsS_eq (h b hb) fun bs hbs => hG (b :: bs) ⟨e ▸ hb, hbs⟩

/-- Telescopes whose binders' types agree after every prefix of the right
length agree along every fitting prefix. -/
theorem teleEq_of {X X' : List ZFSet.{u}} :
    (Δ Δ' : List (List ZFSet.{u} → ZFSet.{u})) → (i : Nat) → Δ.length = Δ'.length →
    (∀ j (h : j < Δ.length) (h' : j < Δ'.length) (bs : List ZFSet.{u}), bs.length = i + j →
      Δ[j] (bs ++ X) = Δ'[j] (bs ++ X')) →
    ∀ pre : List ZFSet.{u}, pre.length = i → TeleEq Δ (pre ++ X) Δ' (pre ++ X')
  | [], [], _, _, _, _, _ => trivial
  | [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _ => by simp at h
  | A :: Δ, A' :: Δ', i, hl, h, pre, hp =>
    ⟨h 0 (by simp) (by simp) pre (by simpa using hp), fun b _ =>
      teleEq_of Δ Δ' (i + 1) (by simpa using hl)
        (fun j hj hj' bs hbs => h (j + 1) (by simpa using hj) (by simpa using hj') bs (by omega))
        (b :: pre) (by simp [hp])⟩

variable (cs : List SCtor.{u}) (a : List ZFSet.{u})

/-! ## Fields -/

/-- `fs` fit the fields `Fs`, after the fields `pre` (newest first), with `R`
saying which values a recursive field may take at which indices. The fields
after a recursive field see it as `∅`: no term of the kernel's declaration
mentions it (`Ctor.recursiveUnused`). -/
def FieldsOk (R : List ZFSet.{u} → ZFSet.{u} → Prop) :
    List SField.{u} → List ZFSet.{u} → List ZFSet.{u} → Prop
  | [], _, [] => True
  | .plain A _ :: Fs, pre, x :: xs => x ∈ₛ El (A (pre ++ a.reverse)) ∧ FieldsOk R Fs (x :: pre) xs
  | .recur i Δ ys :: Fs, pre, x :: xs => Fits R (idxs i ys) Δ (pre ++ a.reverse) x ∧ FieldsOk R Fs (empty :: pre) xs
  | _, _, _ => False

/-- The fields as the fields after them see them. -/
def zeroed : List SField.{u} → List ZFSet.{u} → List ZFSet.{u}
  | .plain _ _ :: Fs, x :: xs => x :: zeroed Fs xs
  | .recur _ _ _ :: Fs, _ :: xs => empty :: zeroed Fs xs
  | _, xs => xs

variable {a}

theorem FieldsOk.mono {R R' : List ZFSet.{u} → ZFSet.{u} → Prop} (h : ∀ ys x, R ys x → R' ys x) :
    {Fs : List SField.{u}} → {pre fs : List ZFSet.{u}} → FieldsOk a R Fs pre fs → FieldsOk a R' Fs pre fs
  | [], _, [], _ => trivial
  | .plain _ _ :: _, _, _ :: _, ⟨hx, hs⟩ => ⟨hx, FieldsOk.mono h hs⟩
  | .recur _ _ _ :: _, _, _ :: _, ⟨hx, hs⟩ => ⟨hx.mono h, FieldsOk.mono h hs⟩

theorem FieldsOk.and {R R' : List ZFSet.{u} → ZFSet.{u} → Prop} :
    {Fs : List SField.{u}} → {pre fs : List ZFSet.{u}} → FieldsOk a R Fs pre fs → FieldsOk a R' Fs pre fs →
    FieldsOk a (fun ys x => R ys x ∧ R' ys x) Fs pre fs
  | [], _, [], _, _ => trivial
  | .plain _ _ :: _, _, _ :: _, ⟨hx, hs⟩, ⟨_, hs'⟩ => ⟨hx, FieldsOk.and hs hs'⟩
  | .recur _ _ _ :: _, _, _ :: _, ⟨hx, hs⟩, ⟨hx', hs'⟩ => ⟨hx.and hx', FieldsOk.and hs hs'⟩

/-- A field's value, and each value of a branching field at binders that
fit, is built into a set the fields are built into. -/
theorem Fun.below {L : List ZFSet.{u} → ZFSet.{u} → Prop} {w : ZFSet.{u}} :
    {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E : List ZFSet.{u}} → {x : ZFSet.{u}} →
    Below x w → Fun Δ E L x → Fun Δ E (fun E y => L E y ∧ Below y w) x
  | [], _, _, hw, hx => ⟨hx, hw⟩
  | A :: _, E, x, hw, ⟨e, hx⟩ => ⟨e, fun b hb => by
    have hpair : pair b (app x b) ∈ₛ x := by
      rw [e]; exact mem_lam.2 ⟨b, hb, by rw [← e]⟩
    have h1 : Below (app x b) x :=
      (below_of_mem (mem_upair.2 (Or.inr rfl))).mem (mem_upair.2 (Or.inr rfl)) |>.mem hpair
    exact Fun.below (h1.trans hw) (hx b hb)⟩

theorem FieldsOk.below {R : List ZFSet.{u} → ZFSet.{u} → Prop} {w : ZFSet.{u}} :
    {Fs : List SField.{u}} → {pre fs : List ZFSet.{u}} → FieldsOk a R Fs pre fs →
    (∀ x ∈ fs, Below x w) → FieldsOk a (fun ys y => R ys y ∧ Below y w) Fs pre fs
  | [], _, [], _, _ => trivial
  | .plain _ _ :: _, _, _ :: _, ⟨hx, hs⟩, hw =>
    ⟨hx, FieldsOk.below hs fun y hy => hw y (List.mem_cons_of_mem _ hy)⟩
  | .recur _ _ _ :: _, _, x :: _, ⟨hx, hs⟩, hw =>
    ⟨Fun.below (hw x List.mem_cons_self) hx, FieldsOk.below hs fun y hy => hw y (List.mem_cons_of_mem _ hy)⟩

theorem below_tuple {x : ZFSet.{u}} : {xs : List ZFSet.{u}} → x ∈ xs → Below x (tuple xs)
  | y :: _, h => by
    rcases List.mem_cons.1 h with e | h
    · subst e
      exact (below_of_mem (mem_singleton.2 rfl)).mem (mem_upair.2 (Or.inl rfl))
    · exact (below_tuple h).trans
        ((below_of_mem (mem_upair.2 (Or.inr rfl))).mem (mem_upair.2 (Or.inr rfl)))

theorem FieldsOk.length {R : List ZFSet.{u} → ZFSet.{u} → Prop} :
    {Fs : List SField.{u}} → {pre fs : List ZFSet.{u}} → FieldsOk a R Fs pre fs → fs.length = Fs.length
  | [], _, [], _ => rfl
  | .plain _ _ :: _, _, _ :: _, ⟨_, hs⟩ => congrArg (· + 1) (FieldsOk.length hs)
  | .recur _ _ _ :: _, _, _ :: _, ⟨_, hs⟩ => congrArg (· + 1) (FieldsOk.length hs)

/-- A recursive field's value is a function of its binders. -/
theorem FieldsOk.recAt {R : List ZFSet.{u} → ZFSet.{u} → Prop} :
    {Fs : List SField.{u}} → {pre fs : List ZFSet.{u}} → FieldsOk a R Fs pre fs →
    ∀ (i p : Nat) (Δ : List (List ZFSet.{u} → ZFSet.{u})) (ys : List ZFSet.{u} → List ZFSet.{u}),
    Fs[i]? = some (.recur p Δ ys) →
    ∃ x, fs[i]? = some x ∧ Fits R (idxs p ys) Δ ((zeroed Fs (fs.take i)).reverse ++ pre ++ a.reverse) x
  | [], _, [], _, _, _, _, _, h => by simp at h
  | .plain _ _ :: _, _, _ :: _, ⟨_, hs⟩, 0, _, _, _, h => by simp at h
  | .plain _ _ :: _, _, x :: _, ⟨_, hs⟩, i + 1, p, Δ, ys, h => by
    have := hs.recAt i p Δ ys (by simpa using h)
    simpa [zeroed] using this
  | .recur _ _ _ :: _, _, x :: _, ⟨hx, _⟩, 0, p, Δ, ys, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, SField.recur.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨x, rfl, by simpa [zeroed] using hx⟩
  | .recur _ _ _ :: _, _, x :: _, ⟨_, hs⟩, i + 1, p, Δ, ys, h => by
    have := hs.recAt i p Δ ys (by simpa using h)
    simpa [zeroed] using this

theorem zeroed_length : (Fs : List SField.{u}) → (fs : List ZFSet.{u}) → (zeroed Fs fs).length = fs.length
  | .plain _ _ :: Fs, _ :: xs => congrArg (· + 1) (zeroed_length Fs xs)
  | .recur _ _ _ :: Fs, _ :: xs => congrArg (· + 1) (zeroed_length Fs xs)
  | [], _ => rfl
  | _ :: _, [] => by cases ‹SField› <;> rfl

/-! ## The family -/

/-- A value: its constructor's number and its fields. -/
def val (c : Nat) (fs : List ZFSet.{u}) : ZFSet.{u} := pair (nat c) (tuple fs)

theorem val_inj {c c' : Nat} {fs fs' : List ZFSet.{u}} (h : val c fs = val c' fs') :
    c = c' ∧ fs = fs' :=
  let ⟨e₁, e₂⟩ := pair_inj h
  ⟨nat_inj e₁, tuple_inj e₂⟩

/-- A value's fields are built into it. -/
theorem below_val {x : ZFSet.{u}} {c : Nat} {fs : List ZFSet.{u}} (h : x ∈ fs) : Below x (val c fs) :=
  (below_tuple h).trans ((below_of_mem (mem_upair.2 (Or.inr rfl))).mem (mem_upair.2 (Or.inr rfl)))

variable (a)

/-- The indices of constructor `C`'s value with fields `fs`, its member's
number first. -/
def resultOf (C : SCtor.{u}) (fs : List ZFSet.{u}) : List ZFSet.{u} :=
  nat C.member :: C.result ((zeroed C.fields fs).reverse ++ a.reverse)

/-- `Q` holds of every constructor applied to fields related by `Q`. -/
def Closed (Q : List ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  ∀ (c : Nat) (C : SCtor.{u}) fs, cs[c]? = some C → FieldsOk a Q C.fields [] fs → Q (resultOf a C fs) (val C.tag fs)

/-- The values of the family at indices `xs`: the least relation closed
under the constructors. A branching field takes a value at every element of
its domain, so the family is not reached in `ω` stages; a universe bounds it
by its closure under well-founded trees (`IsUniverse.w_mem`). -/
def Member (xs : List ZFSet.{u}) (v : ZFSet.{u}) : Prop := ∀ Q, Closed cs a Q → Q xs v

variable {cs a}

theorem Member.intro {c : Nat} {C : SCtor.{u}} {fs : List ZFSet.{u}} (hc : cs[c]? = some C)
    (hf : FieldsOk a (Member cs a) C.fields [] fs) : Member cs a (resultOf a C fs) (val C.tag fs) :=
  fun Q hQ => hQ c C fs hc (hf.mono fun _ _ h => h Q hQ)

/-- Induction on the family. -/
theorem Member.induction {Q : List ZFSet.{u} → ZFSet.{u} → Prop}
    (step : ∀ (c : Nat) (C : SCtor.{u}) fs, cs[c]? = some C →
      FieldsOk a (fun ys x => Member cs a ys x ∧ Q ys x) C.fields [] fs →
      Q (resultOf a C fs) (val C.tag fs))
    {xs : List ZFSet.{u}} {v : ZFSet.{u}} (h : Member cs a xs v) : Q xs v :=
  (h (fun ys x => Member cs a ys x ∧ Q ys x) fun c C fs hc hf =>
    ⟨Member.intro hc (hf.mono fun _ _ h => h.1), step c C fs hc hf⟩).2

theorem Member.cases {xs : List ZFSet.{u}} {v : ZFSet.{u}} (h : Member cs a xs v) :
    ∃ (c : Nat) (C : SCtor.{u}) (fs : List ZFSet.{u}), cs[c]? = some C ∧ FieldsOk a (Member cs a) C.fields [] fs ∧
      xs = resultOf a C fs ∧ v = val C.tag fs :=
  Member.induction (Q := fun xs v => ∃ (c : Nat) (C : SCtor.{u}) (fs : List ZFSet.{u}), cs[c]? = some C ∧ FieldsOk a (Member cs a) C.fields [] fs ∧
      xs = resultOf a C fs ∧ v = val C.tag fs)
    (fun c C fs hc hf => ⟨c, C, fs, hc, hf.mono fun _ _ h => h.1, rfl, rfl⟩) h

/-! ## Shapes

A value's shape is its constructor and its fields as the fields after them
see them; its positions are its recursive fields with fitting binders. -/

variable (a)

/-- `zs` are fields with each recursive one `∅`. -/
def ShapeOk : List SField.{u} → List ZFSet.{u} → List ZFSet.{u} → Prop
  | [], _, [] => True
  | .plain A _ :: Fs, pre, z :: zs => z ∈ₛ El (A (pre ++ a.reverse)) ∧ ShapeOk Fs (z :: pre) zs
  | .recur _ _ _ :: Fs, pre, z :: zs => z = empty ∧ ShapeOk Fs (empty :: pre) zs
  | _, _, _ => False

/-- The tuples of fields with each recursive one `∅`. -/
noncomputable def shapes : List SField.{u} → List ZFSet.{u} → ZFSet.{u}
  | [], _ => singleton empty
  | .plain A _ :: Fs, pre =>
    sUnion (image (fun x => image (fun t => pair x t) (shapes Fs (x :: pre))) (El (A (pre ++ a.reverse))))
  | .recur _ _ _ :: Fs, pre => image (fun t => pair empty t) (shapes Fs (empty :: pre))

variable {a}

theorem ShapeOk.length : {Fs : List SField.{u}} → {pre zs : List ZFSet.{u}} → ShapeOk a Fs pre zs →
    zs.length = Fs.length
  | [], _, [], _ => rfl
  | .plain _ _ :: _, _, _ :: _, ⟨_, h⟩ => congrArg (· + 1) h.length
  | .recur _ _ _ :: _, _, _ :: _, ⟨_, h⟩ => congrArg (· + 1) h.length

theorem mem_shapes : {Fs : List SField.{u}} → {pre : List ZFSet.{u}} → {t : ZFSet.{u}} →
    (t ∈ₛ shapes a Fs pre ↔ ∃ zs, t = tuple zs ∧ ShapeOk a Fs pre zs)
  | [], pre, t => by
    rw [shapes, mem_singleton]
    exact ⟨fun h => ⟨[], h, trivial⟩, fun ⟨zs, e, h⟩ => by
      cases zs with
      | nil => exact e
      | cons _ _ => exact h.elim⟩
  | .plain A l :: Fs, pre, t => by
    rw [shapes, mem_sUnion]
    constructor
    · rintro ⟨s, hs, ht⟩
      let ⟨x, hx, e⟩ := mem_image.1 hs
      subst e
      let ⟨t', ht', e⟩ := mem_image.1 ht
      subst e
      let ⟨zs, e, h⟩ := mem_shapes.1 ht'
      subst e
      exact ⟨x :: zs, rfl, hx, h⟩
    · rintro ⟨zs, rfl, h⟩
      cases zs with
      | nil => exact h.elim
      | cons z zs =>
        exact ⟨_, mem_image.2 ⟨z, h.1, rfl⟩, mem_image.2 ⟨tuple zs, mem_shapes.2 ⟨zs, rfl, h.2⟩, rfl⟩⟩
  | .recur _ Δ ys :: Fs, pre, t => by
    rw [shapes, mem_image]
    constructor
    · rintro ⟨t', ht', rfl⟩
      let ⟨zs, e, h⟩ := mem_shapes.1 ht'
      subst e
      exact ⟨empty :: zs, rfl, rfl, h⟩
    · rintro ⟨zs, rfl, h⟩
      cases zs with
      | nil => exact h.elim
      | cons z zs =>
        obtain ⟨e, h⟩ := h
        subst e
        exact ⟨tuple zs, mem_shapes.2 ⟨zs, rfl, h⟩, rfl⟩

theorem shapeOk_zeroed {R : List ZFSet.{u} → ZFSet.{u} → Prop} :
    {Fs : List SField.{u}} → {pre fs : List ZFSet.{u}} → FieldsOk a R Fs pre fs → ShapeOk a Fs pre (zeroed Fs fs)
  | [], _, [], _ => trivial
  | .plain _ _ :: _, _, _ :: _, ⟨hx, h⟩ => ⟨hx, shapeOk_zeroed h⟩
  | .recur _ _ _ :: _, _, _ :: _, ⟨_, h⟩ => ⟨rfl, shapeOk_zeroed h⟩

variable (a)

/-- The positions of a node with fields `zs`, from field number `j` on: a
recursive field's number with fitting binders. -/
noncomputable def positions : List SField.{u} → List ZFSet.{u} → Nat → List ZFSet.{u} → ZFSet.{u}
  | .plain _ _ :: Fs, pre, j, z :: zs => positions Fs (z :: pre) (j + 1) zs
  | .recur _ Δ _ :: Fs, pre, j, z :: zs =>
    union (image (fun t => pair (nat j) t) (branches Δ (pre ++ a.reverse))) (positions Fs (z :: pre) (j + 1) zs)
  | _, _, _, _ => empty

/-- The fields of a node with fields `zs` and children `F`: a recursive field
is the curried function of the children at its positions. -/
noncomputable def fill (F : ZFSet.{u} → ZFSet.{u}) :
    List SField.{u} → List ZFSet.{u} → Nat → List ZFSet.{u} → List ZFSet.{u}
  | .plain _ _ :: Fs, pre, j, z :: zs => z :: fill F Fs (z :: pre) (j + 1) zs
  | .recur _ Δ _ :: Fs, pre, j, z :: zs =>
    lamsS Δ (pre ++ a.reverse) (fun bs => F (pair (nat j) (tuple bs))) :: fill F Fs (z :: pre) (j + 1) zs
  | _, _, _, _ => []

variable {a}

theorem fill_congr {F F' : ZFSet.{u} → ZFSet.{u}} :
    {Fs : List SField.{u}} → {pre : List ZFSet.{u}} → {j : Nat} → {zs : List ZFSet.{u}} →
    (∀ p, p ∈ₛ positions a Fs pre j zs → F p = F' p) → fill a F Fs pre j zs = fill a F' Fs pre j zs
  | .plain _ _ :: _, _, _, _ :: _, h => by
    simp only [fill]; rw [fill_congr (by simpa [positions] using h)]
  | .recur _ Δ _ :: _, pre, j, _ :: _, h => by
    simp only [fill]
    rw [fill_congr fun p hp => h p (mem_union.2 (Or.inr hp)),
      lamsS_congr fun bs hbs => h _ (mem_union.2 (Or.inl (mem_image.2
        ⟨tuple bs, mem_branches.2 ⟨bs, rfl, hbs⟩, rfl⟩)))]
  | [], _, _, _, _ => rfl
  | .plain _ _ :: _, _, _, [], _ => rfl
  | .recur _ _ _ :: _, _, _, [], _ => rfl

/-- The children of a value with fields `fs`: field number `natOf (fst p)`
at the binders `snd p`. -/
noncomputable def childOf (Fs : List SField.{u}) (fs : List ZFSet.{u}) (p : ZFSet.{u}) : ZFSet.{u} :=
  match Fs[natOf (fst p)]? with
  | some (.recur _ Δ _) => apps (fs.getD (natOf (fst p)) empty) (untuple Δ.length (snd p))
  | _ => empty

/-- A value is the node of its shape and its children. -/
theorem fill_zeroed {R : List ZFSet.{u} → ZFSet.{u} → Prop} {Fs₀ : List SField.{u}} {fs₀ : List ZFSet.{u}} :
    {Fs : List SField.{u}} → {pre fs : List ZFSet.{u}} → (j : Nat) →
    Fs₀.drop j = Fs → fs₀.drop j = fs →
    FieldsOk a R Fs pre fs → fill a (childOf Fs₀ fs₀) Fs pre j (zeroed Fs fs) = fs
  | [], _, [], _, _, _, _ => rfl
  | .plain _ _ :: Fs, pre, x :: fs, j, hF, hf, ⟨_, h⟩ => by
    simp only [zeroed, fill]
    rw [fill_zeroed (j + 1) (by rw [← List.drop_drop, hF]; rfl) (by rw [← List.drop_drop, hf]; rfl) h]
  | .recur q Δ ys :: Fs, pre, x :: fs, j, hF, hf, ⟨hx, h⟩ => by
    simp only [zeroed, fill]
    rw [fill_zeroed (j + 1) (by rw [← List.drop_drop, hF]; rfl) (by rw [← List.drop_drop, hf]; rfl) h]
    congr 1
    have hFj : Fs₀[j]? = some (.recur q Δ ys) := by
      rw [← List.head?_drop, hF]; rfl
    have hfj : fs₀.getD j empty = x := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hf]; rfl
    conv => rhs; rw [← lamsS_apps hx]
    refine lamsS_congr fun bs hbs => ?_
    simp only [childOf, fst_pair, snd_pair, natOf_nat, hFj, hfj]
    rw [← hbs.length, untuple_tuple]

/-- The children at a node's positions are its fields' values. -/
theorem childOf_leaf {R : List ZFSet.{u} → ZFSet.{u} → Prop} {Fs₀ : List SField.{u}} {fs₀ : List ZFSet.{u}} :
    {Fs : List SField.{u}} → {pre fs : List ZFSet.{u}} → (j : Nat) →
    Fs₀.drop j = Fs → fs₀.drop j = fs → FieldsOk a R Fs pre fs →
    ∀ p, p ∈ₛ positions a Fs pre j (zeroed Fs fs) → ∃ ys, R ys (childOf Fs₀ fs₀ p)
  | [], _, [], _, _, _, _, p, hp => absurd hp (not_mem_empty _)
  | .plain _ _ :: Fs, pre, x :: fs, j, hF, hf, ⟨_, h⟩, p, hp =>
    childOf_leaf (j + 1) (by rw [← List.drop_drop, hF]; rfl) (by rw [← List.drop_drop, hf]; rfl) h p
      (by simpa [zeroed, positions] using hp)
  | .recur q Δ ys :: Fs, pre, x :: fs, j, hF, hf, ⟨hx, h⟩, p, hp => by
    simp only [zeroed, positions] at hp
    rcases mem_union.1 hp with hp | hp
    · let ⟨t, ht, e⟩ := mem_image.1 hp
      subst e
      let ⟨bs, e, hbs⟩ := mem_branches.1 ht
      subst e
      have hFj : Fs₀[j]? = some (.recur q Δ ys) := by
        rw [← List.head?_drop, hF]; rfl
      have hfj : fs₀.getD j empty = x := by
        rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hf]; rfl
      refine ⟨idxs q ys (bs.reverse ++ (pre ++ a.reverse)), ?_⟩
      simp only [childOf, fst_pair, snd_pair, natOf_nat, hFj, hfj]
      rw [← hbs.length, untuple_tuple]
      exact hx.leaf hbs
    · exact childOf_leaf (j + 1) (by rw [← List.drop_drop, hF]; rfl) (by rw [← List.drop_drop, hf]; rfl) h p hp

/-! ## In a universe -/

variable (G : ZFSet.{u})

/-- The binders' types are in `G`. -/
def SmallΔ : List (List ZFSet.{u} → ZFSet.{u}) → List ZFSet.{u} → Prop
  | [], _ => True
  | A :: Δ, E => A E ∈ₛ G ∧ ∀ b, b ∈ₛ El (A E) → SmallΔ Δ (b :: E)

variable (a)

/-- Every plain field's type and every binder's type is in `G`, after any
earlier fields that fit their types. -/
def Small : List SField.{u} → List ZFSet.{u} → Prop
  | [], _ => True
  | .plain A _ :: Fs, pre => A (pre ++ a.reverse) ∈ₛ G ∧
      ∀ x, x ∈ₛ El (A (pre ++ a.reverse)) → Small Fs (x :: pre)
  | .recur _ Δ _ :: Fs, pre => SmallΔ G Δ (pre ++ a.reverse) ∧ Small Fs (empty :: pre)

variable {G a}

theorem branches_mem {G : ZFSet.{u}} (hG : IsUniverse G) :
    {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E : List ZFSet.{u}} → SmallΔ G Δ E → branches Δ E ∈ₛ G
  | [], _, _ => hG.singleton_mem hG.empty_mem
  | A :: Δ, E, ⟨hA, hs⟩ => by
    have hEl := hG.snd_mem hA
    exact hG.sUnion_mem (hG.image_mem hEl fun b hb =>
      hG.image_mem (branches_mem hG (hs b hb)) fun t ht =>
        hG.pair_mem (hG.trans _ _ hEl hb) (hG.trans _ _ (branches_mem hG (hs b hb)) ht))

theorem lamsS_mem {G : ZFSet.{u}} (hG : IsUniverse G) :
    {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E : List ZFSet.{u}} → {F : List ZFSet.{u} → ZFSet.{u}} →
    SmallΔ G Δ E → (∀ bs, BranchFit Δ E bs → F bs ∈ₛ G) → lamsS Δ E F ∈ₛ G
  | [], _, _, _, h => h [] trivial
  | _ :: _, _, _, ⟨hA, hs⟩, h =>
    hG.lam_mem (hG.snd_mem hA) fun b hb => lamsS_mem hG (hs b hb) fun bs hbs => h (b :: bs) ⟨hb, hbs⟩

/-- A function of binders whose types are in a universe, with values there,
is there. -/
theorem fun_mem {G : ZFSet.{u}} (hG : IsUniverse G) {L : List ZFSet.{u} → ZFSet.{u} → Prop} :
    {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E : List ZFSet.{u}} → {x : ZFSet.{u}} →
    SmallΔ G Δ E → (∀ E y, L E y → y ∈ₛ G) → Fun Δ E L x → x ∈ₛ G
  | [], _, _, _, h, hx => h _ _ hx
  | _ :: _, _, x, ⟨hA, hs⟩, h, ⟨e, hx⟩ => by
    rw [e]; exact hG.lam_mem (hG.snd_mem hA) fun b hb => fun_mem hG (hs b hb) h (hx b hb)

theorem shapes_mem {G : ZFSet.{u}} (hG : IsUniverse G) :
    {Fs : List SField.{u}} → {pre : List ZFSet.{u}} → Small a G Fs pre → shapes a Fs pre ∈ₛ G
  | [], _, _ => hG.singleton_mem hG.empty_mem
  | .plain A _ :: Fs, pre, ⟨hA, hs⟩ => by
    have hEl := hG.snd_mem hA
    exact hG.sUnion_mem (hG.image_mem hEl fun x hx =>
      hG.image_mem (shapes_mem hG (hs x hx)) fun t ht =>
        hG.pair_mem (hG.trans _ _ hEl hx) (hG.trans _ _ (shapes_mem hG (hs x hx)) ht))
  | .recur _ _ _ :: Fs, pre, ⟨_, hs⟩ =>
    hG.image_mem (shapes_mem hG hs) fun t ht =>
      hG.pair_mem hG.empty_mem (hG.trans _ _ (shapes_mem hG hs) ht)

theorem positions_mem {G : ZFSet.{u}} (hG : IsUniverse G) :
    {Fs : List SField.{u}} → {pre zs : List ZFSet.{u}} → (j : Nat) → Small a G Fs pre →
    ShapeOk a Fs pre zs → positions a Fs pre j zs ∈ₛ G
  | [], _, [], _, _, _ => hG.empty_mem
  | .plain _ _ :: _, _, z :: _, j, ⟨_, hs⟩, ⟨hz, h⟩ => positions_mem hG (j + 1) (hs z hz) h
  | .recur _ _ _ :: _, _, z :: _, j, ⟨hΔ, hs⟩, ⟨hz, h⟩ => by
    subst hz
    refine hG.sUnion_mem (hG.upair_mem _ _ ?_ (positions_mem hG (j + 1) hs h))
    exact hG.image_mem (branches_mem hG hΔ) fun t ht =>
      hG.pair_mem (hG.nat_mem j) (hG.trans _ _ (branches_mem hG hΔ) ht)

theorem fill_mem {G : ZFSet.{u}} (hG : IsUniverse G) {F : ZFSet.{u} → ZFSet.{u}} :
    {Fs : List SField.{u}} → {pre zs : List ZFSet.{u}} → (j : Nat) → Small a G Fs pre →
    ShapeOk a Fs pre zs → (∀ p, p ∈ₛ positions a Fs pre j zs → F p ∈ₛ G) →
    ∀ v ∈ fill a F Fs pre j zs, v ∈ₛ G
  | [], _, [], _, _, _, _ => fun _ h => by simp [fill] at h
  | .plain _ _ :: _, _, z :: _, j, ⟨hA, hs⟩, ⟨hz, h⟩, hF => fun v hv => by
    simp only [fill, List.mem_cons] at hv
    rcases hv with e | hv
    · subst e; exact hG.trans _ _ (hG.snd_mem hA) hz
    · exact fill_mem hG (j + 1) (hs z hz) h (by simpa [positions] using hF) v hv
  | .recur _ _ _ :: _, _, z :: _, j, ⟨hΔ, hs⟩, ⟨hz, h⟩, hF => fun v hv => by
    subst hz
    simp only [fill, List.mem_cons] at hv
    rcases hv with e | hv
    · subst e
      exact lamsS_mem hG hΔ fun bs hbs => hF _ (mem_union.2 (Or.inl (mem_image.2
        ⟨tuple bs, mem_branches.2 ⟨bs, rfl, hbs⟩, rfl⟩)))
    · exact fill_mem hG (j + 1) hs h (fun p hp => hF p (mem_union.2 (Or.inr hp))) v hv

/-- The fields of constructor `c`. -/
def fieldsOf (cs : List SCtor.{u}) (c : Nat) : List SField.{u} := (cs[c]?.map SCtor.fields).getD []

variable (cs a)

/-- The shapes of every constructor. -/
noncomputable def allShapes : ZFSet.{u} := unions ((List.range cs.length).map fun c =>
  image (fun t => pair (nat c) t) (shapes a (fieldsOf cs c) []))

/-- A shape's positions. -/
noncomputable def posOf (t : ZFSet.{u}) : ZFSet.{u} :=
  positions a (fieldsOf cs (natOf (fst t))) [] 0 (untuple (fieldsOf cs (natOf (fst t))).length (snd t))

/-- The tag of constructor `c`. -/
def tagOf (cs : List SCtor.{u}) (c : Nat) : Nat := (cs[c]?.map SCtor.tag).getD 0

/-- The node of a shape and its children. -/
noncomputable def supOf (t : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  val (tagOf cs (natOf (fst t))) (fill a F (fieldsOf cs (natOf (fst t))) [] 0
    (untuple (fieldsOf cs (natOf (fst t))).length (snd t)))

variable {cs a}

theorem lt_of_get {c : Nat} {C : SCtor.{u}} (hc : cs[c]? = some C) : c < cs.length := by
  rcases Nat.lt_or_ge c cs.length with h | h
  · exact h
  · rw [List.getElem?_eq_none h] at hc; cases hc

theorem fieldsOf_get {c : Nat} {C : SCtor.{u}} (hc : cs[c]? = some C) : fieldsOf cs c = C.fields := by
  simp [fieldsOf, hc]

theorem mem_allShapes {t : ZFSet.{u}} :
    t ∈ₛ allShapes cs a ↔ ∃ c C zs, cs[c]? = some C ∧ ShapeOk a C.fields [] zs ∧ t = pair (nat c) (tuple zs) := by
  rw [allShapes, mem_unions]
  constructor
  · rintro ⟨s, hs, ht⟩
    let ⟨c, hc, e⟩ := List.mem_map.1 hs
    subst e
    have hc' : c < cs.length := List.mem_range.1 hc
    let ⟨t', ht', e⟩ := mem_image.1 ht
    subst e
    let ⟨zs, e, h⟩ := mem_shapes.1 ht'
    subst e
    refine ⟨c, cs[c], zs, List.getElem?_eq_getElem hc', ?_, rfl⟩
    rwa [fieldsOf_get (List.getElem?_eq_getElem hc')] at h
  · rintro ⟨c, C, zs, hc, h, rfl⟩
    refine ⟨_, List.mem_map.2 ⟨c, List.mem_range.2 (lt_of_get hc), rfl⟩, mem_image.2 ⟨tuple zs, ?_, rfl⟩⟩
    rw [fieldsOf_get hc]
    exact mem_shapes.2 ⟨zs, rfl, h⟩

theorem posOf_pair {c : Nat} {C : SCtor.{u}} {zs : List ZFSet.{u}} (hc : cs[c]? = some C)
    (h : ShapeOk a C.fields [] zs) : posOf cs a (pair (nat c) (tuple zs)) = positions a C.fields [] 0 zs := by
  simp only [posOf, fst_pair, snd_pair, natOf_nat, fieldsOf_get hc]
  rw [← h.length, untuple_tuple]

theorem supOf_pair {c : Nat} {C : SCtor.{u}} {zs : List ZFSet.{u}} (hc : cs[c]? = some C)
    (h : ShapeOk a C.fields [] zs) (F : ZFSet.{u} → ZFSet.{u}) :
    supOf cs a (pair (nat c) (tuple zs)) F = val C.tag (fill a F C.fields [] 0 zs) := by
  simp only [supOf, tagOf, fst_pair, snd_pair, natOf_nat, fieldsOf_get hc, hc, Option.map_some,
    Option.getD_some]
  rw [← h.length, untuple_tuple]

/-- At parameters whose types are in a universe, a set of that universe
holds the family. -/
theorem exists_bound {G : ZFSet.{u}} (hG : IsUniverse G)
    (hs : ∀ (c : Nat) (C : SCtor.{u}), cs[c]? = some C → Small a G C.fields []) :
    ∃ X, X ∈ₛ G ∧ ∀ xs v, Member cs a xs v → v ∈ₛ X := by
  obtain ⟨X, hX, hclosed⟩ := hG.w_mem (allShapes cs a) (posOf cs a) (supOf cs a)
    (hG.unions_mem _ fun s hs' => by
      let ⟨c, hc, e⟩ := List.mem_map.1 hs'
      subst e
      have hc' : c < cs.length := List.mem_range.1 hc
      have hsm : Small a G (fieldsOf cs c) [] := by
        rw [fieldsOf_get (List.getElem?_eq_getElem hc')]
        exact hs c _ (List.getElem?_eq_getElem hc')
      exact hG.image_mem (shapes_mem hG hsm) fun t ht =>
        hG.pair_mem (hG.nat_mem c) (hG.trans _ _ (shapes_mem hG hsm) ht))
    (fun t ht => by
      let ⟨c, C, zs, hc, h, e⟩ := mem_allShapes.1 ht
      subst e
      rw [posOf_pair hc h]
      exact positions_mem hG 0 (hs c C hc) h)
    (fun t F F' ht hF => by
      let ⟨c, C, zs, hc, h, e⟩ := mem_allShapes.1 ht
      subst e
      rw [supOf_pair hc h, supOf_pair hc h, fill_congr (by rwa [posOf_pair hc h] at hF)])
    (fun t F ht hF => by
      let ⟨c, C, zs, hc, h, e⟩ := mem_allShapes.1 ht
      subst e
      rw [posOf_pair hc h] at hF
      rw [supOf_pair hc h]
      exact hG.pair_mem (hG.nat_mem C.tag) (hG.tuple_mem _ (fill_mem hG 0 (hs c C hc) h hF)))
  refine ⟨X, hX, fun xs v hv => ?_⟩
  refine Member.induction (Q := fun _ v => v ∈ₛ X) (fun c C fs hc hf => ?_) hv
  have hsh := shapeOk_zeroed hf
  have ht : pair (nat c) (tuple (zeroed C.fields fs)) ∈ₛ allShapes cs a :=
    mem_allShapes.2 ⟨c, C, _, hc, hsh, rfl⟩
  have := hclosed _ (childOf C.fields fs) ht fun p hp => by
    rw [posOf_pair hc hsh] at hp
    let ⟨_, h⟩ := childOf_leaf (Fs₀ := C.fields) (fs₀ := fs) 0 rfl rfl hf p hp
    exact h.2
  rwa [supOf_pair hc hsh, fill_zeroed (Fs₀ := C.fields) (fs₀ := fs) 0 List.drop_zero List.drop_zero hf] at this

variable (cs a)

/-- Some set holds every value of the family. -/
def Bounded : Prop := ∃ X, ∀ xs v, Member cs a xs v → v ∈ₛ X

open Classical in
/-- The values of the family at any indices. -/
noncomputable def members : ZFSet.{u} :=
  if h : Bounded cs a then sep (fun v => ∃ xs, Member cs a xs v) (Classical.choose h) else empty

/-- The family at indices `xs`. -/
noncomputable def famSet (xs : List ZFSet.{u}) : ZFSet.{u} := sep (Member cs a xs) (members cs a)

variable {cs a}

theorem bounded_of {G : ZFSet.{u}} (hG : IsUniverse G)
    (hs : ∀ (c : Nat) (C : SCtor.{u}), cs[c]? = some C → Small a G C.fields []) : Bounded cs a :=
  let ⟨X, _, h⟩ := exists_bound hG hs
  ⟨X, h⟩

theorem mem_members (hb : Bounded cs a) {v : ZFSet.{u}} : v ∈ₛ members cs a ↔ ∃ xs, Member cs a xs v := by
  rw [members, dite_eq_left hb, mem_sep]
  exact ⟨fun h => h.2, fun ⟨xs, h⟩ => ⟨Classical.choose_spec hb xs v h, xs, h⟩⟩

theorem mem_famSet (hb : Bounded cs a) {xs : List ZFSet.{u}} {v : ZFSet.{u}} :
    v ∈ₛ famSet cs a xs ↔ Member cs a xs v := by
  rw [famSet, mem_sep, mem_members hb]
  exact ⟨fun h => h.2, fun h => ⟨⟨xs, h⟩, h⟩⟩

theorem famSet_mem {G : ZFSet.{u}} (hG : IsUniverse G)
    (hs : ∀ (c : Nat) (C : SCtor.{u}), cs[c]? = some C → Small a G C.fields [])
    (xs : List ZFSet.{u}) : famSet cs a xs ∈ₛ G := by
  let ⟨X, hX, h⟩ := exists_bound hG hs
  have e : famSet cs a xs = sep (Member cs a xs) X := ext fun v => by
    rw [mem_famSet ⟨X, h⟩, mem_sep]
    exact ⟨fun hv => ⟨h xs v hv, hv⟩, fun hv => hv.2⟩
  rw [e]
  exact hG.sep_mem hX

/-! ## The label -/

variable (cs a)

/-- What the label records for a recursive field: each binder's type and, at
fitting binders, the family's elements at the field's indices. -/
noncomputable def recCode (ys : List ZFSet.{u} → List ZFSet.{u}) :
    List (List ZFSet.{u} → ZFSet.{u}) → List ZFSet.{u} → ZFSet.{u}
  | [], E => famSet cs a (ys E)
  | A :: Δ, E => pair (A E) (lam (El (A E)) fun b => recCode ys Δ (b :: E))

/-- What the label records for a field, in an environment. -/
noncomputable def fieldCode (env : List ZFSet.{u}) : Option SField.{u} → ZFSet.{u}
  | some (.plain A _) => A env
  | some (.recur i Δ ys) => recCode cs a (idxs i ys) Δ env
  | none => empty

/-- Field `j` of `C` as a function of the fields before it. -/
noncomputable def fieldLabel (C : SCtor.{u}) (j : Nat) : ZFSet.{u} :=
  lam (shapes a (C.fields.take j) [])
    fun t => fieldCode cs a ((untuple j t).reverse ++ a.reverse) C.fields[j]?

noncomputable def ctorLabel (C : SCtor.{u}) : ZFSet.{u} :=
  tuple ((List.range C.fields.length).map (fieldLabel cs a C))

noncomputable def label : ZFSet.{u} := tuple (cs.map (ctorLabel cs a))

/-- The code of the family at `a` and `xs`, for member `i` of declaration
number `k`. -/
noncomputable def dataCode (k i : Nat) (xs : List ZFSet.{u}) : ZFSet.{u} :=
  pair (pair (nat 4) (pair (pair (nat k) (nat i)) (label cs a))) (famSet cs a xs)

variable {cs a}

theorem El_dataCode (k i : Nat) (xs : List ZFSet.{u}) : El (dataCode cs a k i xs) = famSet cs a xs :=
  El_code _ _

theorem tag_dataCode (k i : Nat) (xs : List ZFSet.{u}) : tag (dataCode cs a k i xs) = nat 4 := by
  simp only [tag, dataCode, fst_pair]

theorem dataCode_label {k k' i i' : Nat} {a' xs xs' : List ZFSet.{u}}
    (h : dataCode cs a k i xs = dataCode cs a' k' i' xs') : label cs a = label cs a' :=
  (pair_inj (pair_inj (pair_inj h).1).2).2

/-- Equal labels give equal field codes, at every prefix whose recursive
fields are `∅`. -/
theorem fieldCode_eq {a' : List ZFSet.{u}} (h : label cs a = label cs a') {c : Nat} {C : SCtor.{u}}
    (hc : cs[c]? = some C) {j : Nat} (hj : j < C.fields.length) {pre : List ZFSet.{u}}
    (hpre : ShapeOk a (C.fields.take j) [] pre) :
    fieldCode cs a (pre.reverse ++ a.reverse) C.fields[j]? =
      fieldCode cs a' (pre.reverse ++ a'.reverse) C.fields[j]? := by
  have hl := tuple_inj h
  have hc' := lt_of_get hc
  have eC : cs[c] = C := by rw [List.getElem?_eq_getElem hc'] at hc; exact Option.some.inj hc
  have e1 : ctorLabel cs a C = ctorLabel cs a' C := by
    have := congrArg (fun l => l[c]?) hl
    simp only [List.getElem?_map, List.getElem?_eq_getElem hc', eC, Option.map_some,
      Option.some.injEq] at this
    exact this
  have e2 : fieldLabel cs a C j = fieldLabel cs a' C j := by
    have := congrArg (fun l => l[j]?) (tuple_inj e1)
    simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at this
    exact this
  have hlen : pre.length = j := by
    rw [hpre.length, List.length_take]; omega
  have ht : tuple pre ∈ₛ shapes a (C.fields.take j) [] := mem_shapes.2 ⟨pre, rfl, hpre⟩
  unfold fieldLabel at e2
  have := lam_eq_app e2 ht
  have e3 : untuple j (tuple pre) = pre := hlen ▸ untuple_tuple pre
  rw [e3] at this
  exact this

theorem Small.take {G : ZFSet.{u}} : {Fs : List SField.{u}} → {pre : List ZFSet.{u}} → {j : Nat} →
    Small a G Fs pre → Small a G (Fs.take j) pre
  | [], _, _, _ => by simp [Small]
  | _ :: _, _, 0, _ => by simp [Small]
  | .plain _ _ :: _, _, _ + 1, h => ⟨h.1, fun x hx => Small.take (h.2 x hx)⟩
  | .recur _ _ _ :: _, _, _ + 1, h => ⟨h.1, Small.take h.2⟩

/-- The fields after a prefix whose recursive fields are `∅` stay small. -/
theorem Small.after {G : ZFSet.{u}} :
    {Fs Gs : List SField.{u}} → {pre zs : List ZFSet.{u}} → Small a G (Fs ++ Gs) pre →
    ShapeOk a Fs pre zs → Small a G Gs (zs.reverse ++ pre)
  | [], _, _, [], h, _ => h
  | .plain _ _ :: _, _, _, z :: _, ⟨_, h⟩, ⟨hz, hs⟩ => by
    have := Small.after (h z hz) hs
    simpa using this
  | .recur _ _ _ :: _, _, _, z :: _, ⟨_, h⟩, ⟨hz, hs⟩ => by
    subst hz
    have := Small.after h hs
    simpa using this

theorem recCode_mem {G : ZFSet.{u}} (hG : IsUniverse G)
    (hs : ∀ (c : Nat) (C : SCtor.{u}), cs[c]? = some C → Small a G C.fields [])
    {ys : List ZFSet.{u} → List ZFSet.{u}} :
    {Δ : List (List ZFSet.{u} → ZFSet.{u})} → {E : List ZFSet.{u}} → SmallΔ G Δ E → recCode cs a ys Δ E ∈ₛ G
  | [], _, _ => famSet_mem hG hs _
  | _ :: _, _, ⟨hA, hΔ⟩ => hG.pair_mem hA (hG.lam_mem (hG.snd_mem hA) fun b hb => recCode_mem hG hs (hΔ b hb))

theorem label_mem {G : ZFSet.{u}} (hG : IsUniverse G)
    (hs : ∀ (c : Nat) (C : SCtor.{u}), cs[c]? = some C → Small a G C.fields []) :
    label cs a ∈ₛ G := by
  refine hG.tuple_mem _ fun l hl => ?_
  let ⟨C, hC, e⟩ := List.mem_map.1 hl
  subst e
  let ⟨c, hc⟩ := List.getElem?_of_mem hC
  refine hG.tuple_mem _ fun f hf => ?_
  let ⟨j, hj, e⟩ := List.mem_map.1 hf
  subst e
  have hj : j < C.fields.length := List.mem_range.1 hj
  have hsm : Small a G (C.fields.take j ++ C.fields.drop j) [] := by
    rw [List.take_append_drop]; exact hs c C hc
  refine hG.lam_mem (shapes_mem hG (Small.take (hs c C hc))) fun t ht => ?_
  let ⟨pre, e, hpre⟩ := mem_shapes.1 ht
  subst e
  have hlen : pre.length = j := by rw [hpre.length, List.length_take]; omega
  have e3 : untuple j (tuple pre) = pre := hlen ▸ untuple_tuple pre
  rw [e3]
  have hrest := Small.after hsm hpre
  rw [List.getElem?_eq_getElem hj]
  rw [List.drop_eq_getElem_cons hj] at hrest
  simp only [List.append_nil] at hrest
  cases hF : C.fields[j] with
  | plain A l =>
    rw [hF] at hrest
    exact hrest.1
  | recur _ Δ ys =>
    rw [hF] at hrest
    exact recCode_mem hG hs hrest.1

/-! ## The recursor -/

/-- The induction hypothesis for a recursive field `x` with binders `Δ`, from
the recursor `f` on its values, for a motive into `@Type m`: the curried
function of `f`'s results, or, into a proposition with binders, its proof
`∅`. -/
noncomputable def ihVal (m : Nat) (f : ZFSet.{u} → ZFSet.{u}) (Δ : List (List ZFSet.{u} → ZFSet.{u}))
    (E : List ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  if Δ = [] ∨ m ≠ 0 then lamsS Δ E fun bs => f (apps x bs) else empty

variable (a)

/-- The recursor's results for the recursive fields, in order: the induction
hypotheses a method takes after the fields. The motive of member `i` is into
`@Type (ml i)`. -/
noncomputable def ihs (ml : Nat → Nat) (f : Nat → ZFSet.{u} → ZFSet.{u}) :
    List SField.{u} → List ZFSet.{u} → List ZFSet.{u} → List ZFSet.{u}
  | .plain _ _ :: Fs, pre, x :: xs => ihs ml f Fs (x :: pre) xs
  | .recur i Δ _ :: Fs, pre, x :: xs => ihVal (ml i) (f i) Δ (pre ++ a.reverse) x :: ihs ml f Fs (empty :: pre) xs
  | _, _, _ => []

variable {a}

theorem ihs_congr {R : List ZFSet.{u} → ZFSet.{u} → Prop} {ml : Nat → Nat} {f g : Nat → ZFSet.{u} → ZFSet.{u}}
    (h : ∀ ys x, R ys x → f (memberOf ys) x = g (memberOf ys) x) :
    {Fs : List SField.{u}} → {pre fs : List ZFSet.{u}} → FieldsOk a R Fs pre fs →
    ihs a ml f Fs pre fs = ihs a ml g Fs pre fs
  | [], _, [], _ => rfl
  | .plain _ _ :: _, _, _ :: _, ⟨_, hs⟩ => by simp only [ihs]; exact ihs_congr h hs
  | .recur _ Δ _ :: _, _, _ :: _, ⟨hx, hs⟩ => by
    simp only [ihs, ihs_congr h hs, ihVal]
    congr 1
    split
    · exact lamsS_congr fun bs hbs => by simpa [idxs] using h _ _ (hx.leaf hbs)
    · rfl


variable (cs a)

/-- `Q` holds of every constructor's value, at its member, and its method's
result, given the results `g` on its recursive fields' values at theirs. -/
def RecClosed (ms : List ZFSet.{u}) (ml : Nat → Nat) (Q : Nat → ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  ∀ (c : Nat) (C : SCtor.{u}) fs (g : Nat → ZFSet.{u} → ZFSet.{u}), cs[c]? = some C →
    FieldsOk a (fun ys x => Member cs a ys x ∧ Q (memberOf ys) x (g (memberOf ys) x)) C.fields [] fs →
    Q C.member (val C.tag fs) (apps (ms[c]?.getD empty) (fs ++ ihs a ml g C.fields [] fs))

/-- The recursor's graph, at member `i`: the least relation closed under the
methods. A value may be in two members, as the empty list is in two nested
occurrences of `List`, so the member is part of it. -/
def RecRel (ms : List ZFSet.{u}) (ml : Nat → Nat) (i : Nat) (v r : ZFSet.{u}) : Prop :=
  ∀ Q, RecClosed cs a ms ml Q → Q i v r

variable {cs a}

theorem RecRel.intro {ms : List ZFSet.{u}} {ml : Nat → Nat} {c : Nat} {C : SCtor.{u}} {fs : List ZFSet.{u}}
    {g : Nat → ZFSet.{u} → ZFSet.{u}} (hc : cs[c]? = some C)
    (hf : FieldsOk a (fun ys x => Member cs a ys x ∧ RecRel cs a ms ml (memberOf ys) x (g (memberOf ys) x))
      C.fields [] fs) :
    RecRel cs a ms ml C.member (val C.tag fs) (apps (ms[c]?.getD empty) (fs ++ ihs a ml g C.fields [] fs)) :=
  fun Q hQ => hQ c C fs g hc (hf.mono fun _ _ h => ⟨h.1, h.2 Q hQ⟩)

theorem RecRel.cases {ms : List ZFSet.{u}} {ml : Nat → Nat} {i : Nat} {v r : ZFSet.{u}}
    (h : RecRel cs a ms ml i v r) :
    ∃ (c : Nat) (C : SCtor.{u}) (fs : List ZFSet.{u}) (g : Nat → ZFSet.{u} → ZFSet.{u}), cs[c]? = some C ∧ C.member = i ∧
      FieldsOk a (fun ys x => Member cs a ys x ∧ RecRel cs a ms ml (memberOf ys) x (g (memberOf ys) x))
        C.fields [] fs ∧
      v = val C.tag fs ∧ r = apps (ms[c]?.getD empty) (fs ++ ihs a ml g C.fields [] fs) := by
  refine (h (fun i v r => RecRel cs a ms ml i v r ∧ ∃ (c : Nat) (C : SCtor.{u}) (fs : List ZFSet.{u}) (g : Nat → ZFSet.{u} → ZFSet.{u}), cs[c]? = some C ∧
      C.member = i ∧
      FieldsOk a (fun ys x => Member cs a ys x ∧ RecRel cs a ms ml (memberOf ys) x (g (memberOf ys) x))
        C.fields [] fs ∧
      v = val C.tag fs ∧ r = apps (ms[c]?.getD empty) (fs ++ ihs a ml g C.fields [] fs))
    fun c C fs g hc hf => ?_).2
  have hf' : FieldsOk a (fun ys x => Member cs a ys x ∧ RecRel cs a ms ml (memberOf ys) x (g (memberOf ys) x))
      C.fields [] fs :=
    hf.mono fun _ _ h => ⟨h.1, h.2.1⟩
  exact ⟨RecRel.intro hc hf', c, C, fs, g, hc, rfl, hf', rfl, rfl⟩

theorem recRel_unique (ht : Tagged cs) {ms : List ZFSet.{u}} {ml : Nat → Nat} {xs : List ZFSet.{u}}
    {v : ZFSet.{u}} (hv : Member cs a xs v) :
    ∀ r r', RecRel cs a ms ml (memberOf xs) v r → RecRel cs a ms ml (memberOf xs) v r' → r = r' := by
  refine Member.induction (Q := fun xs v => ∀ r r', RecRel cs a ms ml (memberOf xs) v r →
    RecRel cs a ms ml (memberOf xs) v r' → r = r') (fun c C fs hc hf => ?_) hv
  intro r r' hr hr'
  simp only [resultOf, memberOf_cons] at hr hr'
  obtain ⟨c₁, C₁, fs₁, g₁, hc₁, hm₁, hf₁, e₁, rfl⟩ := hr.cases
  obtain ⟨c₂, C₂, fs₂, g₂, hc₂, hm₂, hf₂, e₂, rfl⟩ := hr'.cases
  obtain ⟨ht₁, rfl⟩ := val_inj e₁
  obtain ⟨ht₂, rfl⟩ := val_inj e₂
  obtain rfl := ht _ _ _ _ hc₁ hc hm₁ ht₁.symm
  obtain rfl := ht _ _ _ _ hc₂ hc hm₂ ht₂.symm
  rw [hc] at hc₁ hc₂
  cases hc₁; cases hc₂
  rw [ihs_congr (g := g₂) (fun _ x h => h.1.1.2 _ _ h.1.2.2 h.2.2) ((hf.and hf₁).and hf₂)]

open Classical in
theorem recRel_exists {ms : List ZFSet.{u}} {ml : Nat → Nat} {xs : List ZFSet.{u}} {v : ZFSet.{u}}
    (hv : Member cs a xs v) : ∃ r, RecRel cs a ms ml (memberOf xs) v r := by
  refine Member.induction (Q := fun xs v => ∃ r, RecRel cs a ms ml (memberOf xs) v r)
    (fun c C fs hc hf => ?_) hv
  simp only [resultOf, memberOf_cons]
  refine ⟨_, RecRel.intro (g := fun i x => if h : ∃ r, RecRel cs a ms ml i x r then Classical.choose h else empty)
    hc (hf.mono fun ys x h => ⟨h.1, ?_⟩)⟩
  show RecRel cs a ms ml (memberOf ys) x
    (if h : ∃ r, RecRel cs a ms ml (memberOf ys) x r then Classical.choose h else empty)
  rw [dite_eq_left h.2]
  exact Classical.choose_spec h.2

variable (cs a)

open Classical in
/-- The recursor with methods `ms`, for member `i`'s motive into `@Type (ml
i)`, on a value of member `i'`. -/
noncomputable def recV (ms : List ZFSet.{u}) (ml : Nat → Nat) (i' : Nat) (v : ZFSet.{u}) : ZFSet.{u} :=
  if h : ∃ r, RecRel cs a ms ml i' v r then Classical.choose h else empty

variable {cs a}

theorem recRel_recV {ms : List ZFSet.{u}} {ml : Nat → Nat} {xs : List ZFSet.{u}} {v : ZFSet.{u}}
    (hv : Member cs a xs v) : RecRel cs a ms ml (memberOf xs) v (recV cs a ms ml (memberOf xs) v) := by
  have h := recRel_exists (ms := ms) (ml := ml) hv
  unfold recV
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Data-Iota, in sets. -/
theorem recV_val (ht : Tagged cs) {ms : List ZFSet.{u}} {ml : Nat → Nat} {c : Nat} {C : SCtor.{u}}
    {fs : List ZFSet.{u}} (hc : cs[c]? = some C) (hf : FieldsOk a (Member cs a) C.fields [] fs) :
    recV cs a ms ml C.member (val C.tag fs) =
      apps (ms[c]?.getD empty) (fs ++ ihs a ml (recV cs a ms ml) C.fields [] fs) := by
  have hm := Member.intro hc hf
  have e : memberOf (resultOf a C fs) = C.member := memberOf_cons _ _
  have h2 : RecRel cs a ms ml (memberOf (resultOf a C fs)) (val C.tag fs)
      (apps (ms[c]?.getD empty) (fs ++ ihs a ml (recV cs a ms ml) C.fields [] fs)) := by
    rw [e]
    exact RecRel.intro hc (hf.mono fun ys x h => ⟨h, recRel_recV h⟩)
  have := recRel_unique ht hm _ _ (recRel_recV hm) h2
  rwa [e] at this

variable (a)

/-- `r` is an induction hypothesis for the recursive field `x`: the motive
holds at each value of `x`, for a motive into `@Type m`, where `T ys y` is
the motive's type at indices `ys` and value `y`. -/
def IhFit (T : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (m : Nat) (ys : List ZFSet.{u} → List ZFSet.{u})
    (Δ : List (List ZFSet.{u} → ZFSet.{u})) (E : List ZFSet.{u}) (x r : ZFSet.{u}) : Prop :=
  ∃ g : ZFSet.{u} → ZFSet.{u}, r = ihVal m g Δ E x ∧
    ∀ bs, BranchFit Δ E bs → g (apps x bs) ∈ₛ El (T (ys (bs.reverse ++ E)) (apps x bs))

/-- `rs` are induction hypotheses for the fields `fs`. -/
def IhsOk (T : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (ml : Nat → Nat) :
    List SField.{u} → List ZFSet.{u} → List ZFSet.{u} → List ZFSet.{u} → Prop
  | [], _, [], [] => True
  | .plain _ _ :: Fs, pre, x :: xs, rs => IhsOk T ml Fs (x :: pre) xs rs
  | .recur i Δ ys :: Fs, pre, x :: xs, r :: rs =>
    IhFit T (ml i) (idxs i ys) Δ (pre ++ a.reverse) x r ∧ IhsOk T ml Fs (empty :: pre) xs rs
  | _, _, _, _ => False

variable {a}

theorem ihsOk_of {T : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {ml : Nat → Nat}
    {f : Nat → ZFSet.{u} → ZFSet.{u}} :
    {Fs : List SField.{u}} → {pre fs : List ZFSet.{u}} →
    FieldsOk a (fun ys x => f (memberOf ys) x ∈ₛ El (T ys x)) Fs pre fs →
    IhsOk a T ml Fs pre fs (ihs a ml f Fs pre fs)
  | [], _, [], _ => trivial
  | .plain _ _ :: _, _, _ :: _, ⟨_, hs⟩ => by simp only [IhsOk, ihs]; exact ihsOk_of hs
  | .recur _ _ _ :: _, _, _ :: _, ⟨hx, hs⟩ =>
    ⟨⟨_, rfl, fun _ hbs => by simpa using hx.leaf hbs⟩, ihsOk_of hs⟩

/-- Data-Elim, in sets: methods that take fitting fields and induction
hypotheses into the motive make the recursor land in the motive. -/
theorem recV_mem (ht : Tagged cs) {ms : List ZFSet.{u}} {ml : Nat → Nat}
    {T : List ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hm : ∀ (c : Nat) (C : SCtor.{u}) (fs : List ZFSet.{u}), cs[c]? = some C →
      FieldsOk a (Member cs a) C.fields [] fs → ∀ rs, IhsOk a T ml C.fields [] fs rs →
      apps (ms[c]?.getD empty) (fs ++ rs) ∈ₛ El (T (resultOf a C fs) (val C.tag fs)))
    {xs : List ZFSet.{u}} {v : ZFSet.{u}} (h : Member cs a xs v) :
    recV cs a ms ml (memberOf xs) v ∈ₛ El (T xs v) := by
  refine Member.induction (Q := fun xs v => recV cs a ms ml (memberOf xs) v ∈ₛ El (T xs v))
    (fun c C fs hc hf => ?_) h
  have e : memberOf (resultOf a C fs) = C.member := memberOf_cons _ _
  rw [e, recV_val ht hc (hf.mono fun _ _ h => h.1)]
  exact hm c C fs hc (hf.mono fun _ _ h => h.1) _ (ihsOk_of (hf.mono fun _ _ h => h.2))

end Family
