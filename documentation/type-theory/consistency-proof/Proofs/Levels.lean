/-!
# Levels

The kernel's level expressions and its decision procedure for `<=`
(`crates/kernel/src/level.rs`), with the procedure proved sound, complete
and terminating (#498, #479): it answers yes exactly when `a <= b` holds
under every assignment of the parameters (`leq_iff`), and its case splits
are at most `measure a b` deep (`leq_fuel`).

The transcription differs from the Rust in two ways that change no answer.
A normal form's parameters are a list here and a map there; a parameter
listed twice counts at its largest offset, which is what the map keeps.
Numbers are unbounded here and `u32` there.

The rest of the proofs read levels as closed numbers. A level-polymorphic
derivation stands for its instances, one per assignment (see
`Proofs/Consistency.lean`); what makes an instance's level premises hold is
this soundness: the kernel checks them with `Level.leq` once, for all
assignments.
-/

/-- `0`, successor, `max`, `imax` and parameters. -/
inductive Lvl where
  | zero
  | succ (l : Lvl)
  | max (a b : Lvl)
  | imax (a b : Lvl)
  | param (p : Nat)
  deriving DecidableEq

namespace Lvl

/-- A level's value under an assignment of its parameters. -/
def eval (σ : Nat → Nat) : Lvl → Nat
  | zero => 0
  | succ l => eval σ l + 1
  | max a b => Nat.max (eval σ a) (eval σ b)
  | imax a b => if eval σ b = 0 then 0 else Nat.max (eval σ a) (eval σ b)
  | param p => σ p

/-! ## Construction, as `Level::max` and `Level::imax` fold -/

def mkMax : Lvl → Lvl → Lvl
  | zero, b => b
  | a, zero => a
  | a, b => if a = b then a else match a, b with
    | succ x, succ y => succ (mkMax x y)
    | a, b => max a b

def mkImax (a b : Lvl) : Lvl :=
  match b with
  | zero => zero
  | succ _ => mkMax a b
  | b => if a = zero then b else imax a b

theorem eval_mkMax (σ : Nat → Nat) : (a b : Lvl) → eval σ (mkMax a b) = Nat.max (eval σ a) (eval σ b)
  | zero, b => by simp [mkMax, eval]
  | succ x, zero => by simp [mkMax, eval]
  | max x y, zero => by simp [mkMax, eval]
  | imax x y, zero => by simp [mkMax, eval]
  | param p, zero => by simp [mkMax, eval]
  | succ x, succ y => by
    unfold mkMax
    split
    next h => cases h <;> simp
    next => simp [eval, eval_mkMax σ x y, Nat.succ_max_succ]
  | succ _, max _ _ | succ _, imax _ _ | succ _, param _
  | max _ _, succ _ | max _ _, max _ _ | max _ _, imax _ _ | max _ _, param _
  | imax _ _, succ _ | imax _ _, max _ _ | imax _ _, imax _ _ | imax _ _, param _
  | param _, succ _ | param _, max _ _ | param _, imax _ _ | param _, param _ => by
    unfold mkMax
    split
    next h => cases h <;> simp
    next => simp [eval]

theorem eval_mkImax (σ : Nat → Nat) (a b : Lvl) :
    eval σ (mkImax a b) = eval σ (imax a b) := by
  unfold mkImax
  split
  next => simp [eval]
  next => simp [eval_mkMax, eval]
  next =>
    split
    next h => subst h; simp only [eval]; split <;> simp_all
    next => rfl

/-- Parameter `p` replaced by `by`, as `Level::substitute`. -/
def subst : Lvl → Nat → Lvl → Lvl
  | zero, _, _ => zero
  | succ l, p, by_ => succ (subst l p by_)
  | max a b, p, by_ => mkMax (subst a p by_) (subst b p by_)
  | imax a b, p, by_ => mkImax (subst a p by_) (subst b p by_)
  | param q, p, by_ => if q = p then by_ else param q

/-- `σ` with parameter `p` sent to `n`. -/
def update (σ : Nat → Nat) (p n : Nat) : Nat → Nat := fun q => if q = p then n else σ q

theorem eval_subst (σ : Nat → Nat) (p : Nat) (by_ : Lvl) :
    (l : Lvl) → eval σ (subst l p by_) = eval (update σ p (eval σ by_)) l
  | zero => rfl
  | succ l => by simp [subst, eval, eval_subst σ p by_ l]
  | max a b => by simp [subst, eval_mkMax, eval, eval_subst σ p by_ a, eval_subst σ p by_ b]
  | imax a b => by simp [subst, eval_mkImax, eval, eval_subst σ p by_ a, eval_subst σ p by_ b]
  | param q => by
    simp only [subst, update, eval]
    split <;> rfl

/-! ## Max-plus normal forms -/

/-- `max(constant, p + k for (p, k) in params)`, as `MaxPlus`; the kernel's
map is a list here, where a parameter listed twice counts at its largest
offset. -/
structure MaxPlus where
  constant : Nat
  params : List (Nat × Nat)

namespace MaxPlus

/-- One entry's value, `p + k`. -/
def term (σ : Nat → Nat) (pk : Nat × Nat) : Nat := σ pk.1 + pk.2

def eval (σ : Nat → Nat) (m : MaxPlus) : Nat :=
  m.params.foldl (fun acc pk => Nat.max acc (term σ pk)) m.constant

def join (m m' : MaxPlus) : MaxPlus := ⟨Nat.max m.constant m'.constant, m.params ++ m'.params⟩

def plusOne (m : MaxPlus) : MaxPlus := ⟨m.constant + 1, m.params.map fun (p, k) => (p, k + 1)⟩

def isZero (m : MaxPlus) : Bool := m.constant == 0 && m.params.isEmpty

def isNonzero (m : MaxPlus) : Bool := decide (1 ≤ m.constant) || m.params.any fun pk => decide (1 ≤ pk.2)

/-- `m <= m'` under every assignment, as `MaxPlus::leq`. -/
def leq (m m' : MaxPlus) : Bool :=
  decide (m.constant ≤ m'.params.foldl (fun acc pk => Nat.max acc pk.2) m'.constant) &&
    m.params.all fun pk => m'.params.any fun qj => qj.1 == pk.1 && decide (pk.2 ≤ qj.2)

theorem foldl_max_ge (f : Nat × Nat → Nat) :
    (l : List (Nat × Nat)) → (c : Nat) → c ≤ l.foldl (fun acc pk => Nat.max acc (f pk)) c
  | [], _ => Nat.le_refl _
  | x :: l, c => Nat.le_trans (Nat.le_max_left c (f x)) (foldl_max_ge f l _)

theorem foldl_max_mem (f : Nat × Nat → Nat) :
    (l : List (Nat × Nat)) → (c : Nat) → ∀ x ∈ l, f x ≤ l.foldl (fun acc pk => Nat.max acc (f pk)) c
  | [], _, _, h => absurd h List.not_mem_nil
  | y :: l, c, x, h => by
    rcases List.mem_cons.1 h with e | h
    · subst e
      exact Nat.le_trans (Nat.le_max_right c (f x)) (foldl_max_ge f l _)
    · exact foldl_max_mem f l _ x h

/-- The value is the largest of the constant and the entries. -/
theorem foldl_max_le (f : Nat × Nat → Nat) :
    (l : List (Nat × Nat)) → (c n : Nat) → c ≤ n → (∀ x ∈ l, f x ≤ n) →
    l.foldl (fun acc pk => Nat.max acc (f pk)) c ≤ n
  | [], _, _, hc, _ => hc
  | x :: l, _, n, hc, h =>
    foldl_max_le f l _ n (Nat.max_le.2 ⟨hc, h x List.mem_cons_self⟩)
      fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem eval_le_iff (σ : Nat → Nat) (m : MaxPlus) (n : Nat) :
    m.eval σ ≤ n ↔ m.constant ≤ n ∧ ∀ pk ∈ m.params, term σ pk ≤ n :=
  ⟨fun h => ⟨Nat.le_trans (foldl_max_ge _ _ _) h,
      fun pk hpk => Nat.le_trans (foldl_max_mem (term σ) _ _ pk hpk) h⟩,
    fun ⟨hc, hp⟩ => foldl_max_le _ _ _ _ hc hp⟩

theorem le_eval_of_mem (σ : Nat → Nat) (m : MaxPlus) {pk : Nat × Nat} (h : pk ∈ m.params) :
    term σ pk ≤ m.eval σ := foldl_max_mem (term σ) _ _ pk h

theorem constant_le_eval (σ : Nat → Nat) (m : MaxPlus) : m.constant ≤ m.eval σ := foldl_max_ge _ _ _

theorem eval_join (σ : Nat → Nat) (m m' : MaxPlus) :
    (join m m').eval σ = Nat.max (m.eval σ) (m'.eval σ) := by
  apply Nat.le_antisymm
  · rw [eval_le_iff]
    refine ⟨Nat.max_le.2 ⟨Nat.le_trans (constant_le_eval σ m) (Nat.le_max_left _ _),
      Nat.le_trans (constant_le_eval σ m') (Nat.le_max_right _ _)⟩, fun pk hpk => ?_⟩
    rcases List.mem_append.1 hpk with h | h
    · exact Nat.le_trans (le_eval_of_mem σ m h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (le_eval_of_mem σ m' h) (Nat.le_max_right _ _)
  · refine Nat.max_le.2 ⟨?_, ?_⟩ <;> rw [eval_le_iff]
    · exact ⟨Nat.le_trans (Nat.le_max_left m.constant m'.constant) (constant_le_eval σ (join m m')),
        fun pk hpk => le_eval_of_mem σ (join m m') (List.mem_append_left _ hpk)⟩
    · exact ⟨Nat.le_trans (Nat.le_max_right m.constant m'.constant) (constant_le_eval σ (join m m')),
        fun pk hpk => le_eval_of_mem σ (join m m') (List.mem_append_right _ hpk)⟩

theorem foldl_plusOne (σ : Nat → Nat) : (l : List (Nat × Nat)) → (c : Nat) →
    (l.map fun (p, k) => (p, k + 1)).foldl (fun acc pk => Nat.max acc (term σ pk)) (c + 1) =
      l.foldl (fun acc pk => Nat.max acc (term σ pk)) c + 1
  | [], _ => rfl
  | (p, k) :: l, c => by
    simp only [List.map_cons, List.foldl_cons]
    rw [show Nat.max (c + 1) (term σ (p, k + 1)) = Nat.max c (term σ (p, k)) + 1 by
      show Nat.max (c + 1) (σ p + (k + 1)) = Nat.max c (σ p + k) + 1
      simp only [Nat.max_def]
      split <;> split <;> omega]
    exact foldl_plusOne σ l _

theorem eval_plusOne (σ : Nat → Nat) (m : MaxPlus) : (plusOne m).eval σ = m.eval σ + 1 :=
  foldl_plusOne σ m.params m.constant

theorem eval_isZero {m : MaxPlus} (h : m.isZero = true) (σ : Nat → Nat) : m.eval σ = 0 := by
  simp only [isZero, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨hc, hp⟩ := h
  simp [eval, hc, hp]

theorem eval_isNonzero {m : MaxPlus} (h : m.isNonzero = true) (σ : Nat → Nat) : 1 ≤ m.eval σ := by
  simp only [isNonzero, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with h | ⟨pk, hpk, hk⟩
  · exact Nat.le_trans h (constant_le_eval σ m)
  · exact Nat.le_trans (by simp only [term]; omega) (le_eval_of_mem σ m hpk)

theorem leq_sound {m m' : MaxPlus} (h : m.leq m' = true) (σ : Nat → Nat) : m.eval σ ≤ m'.eval σ := by
  simp only [leq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hc, hp⟩ := h
  rw [eval_le_iff]
  refine ⟨Nat.le_trans hc (foldl_max_le _ _ _ _ (constant_le_eval σ m') fun qj hqj =>
    Nat.le_trans (by simp only [term]; omega) (le_eval_of_mem σ m' hqj)), fun pk hpk => ?_⟩
  obtain ⟨qj, hqj, he, hk⟩ := hp pk hpk
  have := le_eval_of_mem σ m' hqj
  simp only [term] at this ⊢
  rw [he] at this
  omega

end MaxPlus

/-- The smallest parameter of a list, `c` if it is smaller, as the first key
of the kernel's map. -/
def minKey (c : Nat) (l : List (Nat × Nat)) : Nat := l.foldl (fun m qk => Nat.min m qk.1) c

theorem minKey_mem : (c : Nat) → (l : List (Nat × Nat)) → minKey c l = c ∨ ∃ qk ∈ l, minKey c l = qk.1
  | c, [] => .inl rfl
  | c, qk :: l => by
    show minKey (Nat.min c qk.1) l = c ∨ ∃ rk ∈ qk :: l, minKey (Nat.min c qk.1) l = rk.1
    rcases minKey_mem (Nat.min c qk.1) l with h | ⟨rk, hrk, h⟩
    · rw [h]; unfold Nat.min; rw [Nat.min_def]
      split
      · exact .inl rfl
      · exact .inr ⟨qk, List.mem_cons_self, rfl⟩
    · exact .inr ⟨rk, List.mem_cons_of_mem _ hrk, h⟩

/-- The normal form, or the parameter to split on, as `Level::max_plus`. -/
def maxPlus : Lvl → Except Nat MaxPlus
  | zero => .ok ⟨0, []⟩
  | succ l => (maxPlus l).map MaxPlus.plusOne
  | max a b => do
    let a ← maxPlus a
    let b ← maxPlus b
    pure (a.join b)
  | imax a b => do
    let b ← maxPlus b
    if b.isZero then pure ⟨0, []⟩
    else if b.isNonzero then do
      let a ← maxPlus a
      pure (a.join b)
    else match b.params with
      | pk :: rest => .error (minKey pk.1 rest)
      | [] => pure ⟨0, []⟩
  | param p => .ok ⟨0, [(p, 0)]⟩

theorem maxPlus_eval (σ : Nat → Nat) : (l : Lvl) → (m : MaxPlus) → l.maxPlus = .ok m →
    eval σ l = m.eval σ
  | zero, m, h => by
    simp only [maxPlus, Except.ok.injEq] at h; subst h; rfl
  | succ l, m, h => by
    simp only [maxPlus] at h
    cases hl : l.maxPlus with
    | error p => rw [hl] at h; cases h
    | ok ml =>
      rw [hl] at h
      cases h
      rw [eval, maxPlus_eval σ l ml hl, MaxPlus.eval_plusOne]
  | max a b, m, h => by
    simp only [maxPlus] at h
    cases ha : a.maxPlus with
    | error p => rw [ha] at h; cases h
    | ok ma =>
      cases hb : b.maxPlus with
      | error p => rw [ha, hb] at h; cases h
      | ok mb =>
        rw [ha, hb] at h
        cases h
        rw [eval, maxPlus_eval σ a ma ha, maxPlus_eval σ b mb hb, MaxPlus.eval_join]
  | imax a b, m, h => by
    simp only [maxPlus] at h
    cases hb : b.maxPlus with
    | error p => rw [hb] at h; cases h
    | ok mb =>
      rw [hb] at h
      simp only [bind, Except.bind] at h
      have eb := maxPlus_eval σ b mb hb
      simp only [eval]
      by_cases hz : mb.isZero = true
      · simp only [hz, ↓reduceIte] at h
        cases h
        rw [eb, MaxPlus.eval_isZero hz σ]; rfl
      · have hz' : mb.isZero = false := by simpa using hz
        simp only [hz', Bool.false_eq_true, ↓reduceIte] at h
        by_cases hn : mb.isNonzero = true
        · simp only [hn, ↓reduceIte] at h
          cases ha : a.maxPlus with
          | error p => rw [ha] at h; cases h
          | ok ma =>
            rw [ha] at h
            cases h
            have := MaxPlus.eval_isNonzero hn σ
            rw [eb]
            simp only [show ¬ mb.eval σ = 0 by omega, ↓reduceIte]
            rw [maxPlus_eval σ a ma ha, MaxPlus.eval_join]
        · have hn' : mb.isNonzero = false := by simpa using hn
          simp only [hn', Bool.false_eq_true, ↓reduceIte] at h
          cases hp : mb.params with
          | cons pk _ => rw [hp] at h; cases h
          | nil =>
            simp [MaxPlus.isZero, hp] at hz
            simp [MaxPlus.isNonzero, hp] at hn
            omega
  | param p, m, h => by
    simp only [maxPlus, Except.ok.injEq] at h
    subst h
    simp [eval, MaxPlus.eval, MaxPlus.term]

/-! ## The comparison -/

/-- `a <= b` for every assignment, as `Level::leq`, with `fuel` bounding the
depth of case splits: the kernel's recursion is this with as much fuel as
its run takes, which `leq_fuel` bounds. -/
def leq : Nat → Lvl → Lvl → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    match a.maxPlus, b.maxPlus with
    | .ok ma, .ok mb => ma.leq mb
    | .error p, _ | .ok _, .error p =>
      leq n (a.subst p zero) (b.subst p zero) &&
        leq n (a.subst p (succ (param p))) (b.subst p (succ (param p)))

-- Algorithm [Level comparison by case split]
/-- Soundness: a yes from the comparison holds under every assignment. -/
theorem leq_sound : (n : Nat) → (a b : Lvl) → leq n a b = true → ∀ σ, eval σ a ≤ eval σ b
  | 0, _, _, h => by simp [leq] at h
  | n + 1, a, b, h => fun σ => by
    have split : ∀ p, leq n (a.subst p zero) (b.subst p zero) = true →
        leq n (a.subst p (succ (param p))) (b.subst p (succ (param p))) = true →
        eval σ a ≤ eval σ b := fun p h0 h1 => by
      cases hp : σ p with
      | zero =>
        have := leq_sound n _ _ h0 σ
        rw [eval_subst, eval_subst] at this
        have e : update σ p (eval σ zero) = σ := by
          funext q; simp only [update, eval]; split <;> simp_all
        rwa [e] at this
      | succ k =>
        let σ' := update σ p k
        have := leq_sound n _ _ h1 σ'
        rw [eval_subst, eval_subst] at this
        have e : update σ' p (eval σ' (succ (param p))) = σ := by
          funext q; simp only [σ', update, eval]; split <;> simp_all
        rwa [e] at this
    simp only [leq] at h
    split at h
    next ma mb ha hb => rw [maxPlus_eval σ a ma ha, maxPlus_eval σ b mb hb]; exact MaxPlus.leq_sound h σ
    next p _ =>
      simp only [Bool.and_eq_true] at h
      exact split p h.1 h.2
    next p _ _ =>
      simp only [Bool.and_eq_true] at h
      exact split p h.1 h.2

/-! ## Completeness and termination

A yes is owed whenever `a <= b` holds under every assignment. Read off the
normal forms, `MaxPlus.leq` is exact; a split keeps the inequality on both
branches, since each branch reads one assignment of the original as another
assignment. What is left is that the splits end: each one lowers `measure`,
the number of undecided `imax` nodes plus the number of parameter
occurrences. Sending `p` to `0` removes every occurrence of `p`; sending it
to `p + 1` decides the `imax` it was chosen for, and neither undoes a
decision elsewhere, because a substituted level takes only values the level
took. Whether a level is undecided is read classically, in the measure only:
the comparison itself computes. -/

/-- Zero under some assignment and not under another. -/
def Undecided (l : Lvl) : Prop := (∃ σ, eval σ l = 0) ∧ ∃ σ, eval σ l ≠ 0

open Classical

/-- The `imax` nodes whose second level is undecided. -/
noncomputable def splits : Lvl → Nat
  | zero => 0
  | succ l => splits l
  | max a b => splits a + splits b
  | imax a b => splits a + splits b + if Undecided b then 1 else 0
  | param _ => 0

/-- The parameter occurrences. -/
def size : Lvl → Nat
  | zero => 0
  | succ l => size l
  | max a b => size a + size b
  | imax a b => size a + size b
  | param _ => 1

/-- What bounds the depth of the comparison's splits. -/
noncomputable def measure (a b : Lvl) : Nat := splits a + splits b + size a + size b

/-- Parameter `p` occurs. -/
def Mentions (p : Nat) : Lvl → Prop
  | zero => False
  | succ l => Mentions p l
  | max a b => Mentions p a ∨ Mentions p b
  | imax a b => Mentions p a ∨ Mentions p b
  | param q => q = p

theorem mkMax_le (f : Lvl → Nat) (hs : ∀ l, f (succ l) = f l) (hm : ∀ a b, f (max a b) = f a + f b) :
    (a b : Lvl) → f (mkMax a b) ≤ f a + f b
  | zero, b => by simp [mkMax]
  | succ x, zero => by simp [mkMax]
  | max x y, zero => by simp [mkMax]
  | imax x y, zero => by simp [mkMax]
  | param p, zero => by simp [mkMax]
  | succ x, succ y => by
    unfold mkMax
    split
    next => omega
    next => rw [hs, hs, hs]; exact mkMax_le f hs hm x y
  | succ _, max _ _ | succ _, imax _ _ | succ _, param _
  | max _ _, succ _ | max _ _, max _ _ | max _ _, imax _ _ | max _ _, param _
  | imax _ _, succ _ | imax _ _, max _ _ | imax _ _, imax _ _ | imax _ _, param _
  | param _, succ _ | param _, max _ _ | param _, imax _ _ | param _, param _ => by
    unfold mkMax
    split
    next => omega
    next => simp only [hm, Nat.le_refl]

theorem mkImax_le (f : Lvl → Nat) (hs : ∀ l, f (succ l) = f l) (hm : ∀ a b, f (max a b) = f a + f b)
    (hz : f zero = 0) (a b : Lvl) (hi : f a + f b ≤ f (imax a b)) : f (mkImax a b) ≤ f (imax a b) := by
  unfold mkImax
  split
  next => omega
  next => exact Nat.le_trans (mkMax_le f hs hm _ _) hi
  next =>
    split
    next => omega
    next => exact Nat.le_refl _

theorem size_subst (p : Nat) (v : Lvl) (hv : size v ≤ 1) : (l : Lvl) → size (subst l p v) ≤ size l
  | zero => Nat.le_refl _
  | succ l => size_subst p v hv l
  | max a b => Nat.le_trans (mkMax_le size (fun _ => rfl) (fun _ _ => rfl) _ _)
      (Nat.add_le_add (size_subst p v hv a) (size_subst p v hv b))
  | imax a b => Nat.le_trans (mkImax_le size (fun _ => rfl) (fun _ _ => rfl) rfl _ _ (Nat.le_refl _))
      (Nat.add_le_add (size_subst p v hv a) (size_subst p v hv b))
  | param q => by
    simp only [subst]
    split
    · exact hv
    · exact Nat.le_refl _

/-- Sending a parameter that occurs to `0` removes an occurrence. -/
theorem size_subst_zero (p : Nat) : (l : Lvl) → Mentions p l → size (subst l p zero) < size l
  | zero, h => h.elim
  | succ l, h => size_subst_zero p l h
  | max a b, h => by
    refine Nat.lt_of_le_of_lt (mkMax_le size (fun _ => rfl) (fun _ _ => rfl) _ _) ?_
    rcases h with h | h
    · exact Nat.add_lt_add_of_lt_of_le (size_subst_zero p a h) (size_subst p zero (by decide) b)
    · exact Nat.add_lt_add_of_le_of_lt (size_subst p zero (by decide) a) (size_subst_zero p b h)
  | imax a b, h => by
    refine Nat.lt_of_le_of_lt (mkImax_le size (fun _ => rfl) (fun _ _ => rfl) rfl _ _ (Nat.le_refl _)) ?_
    show size (subst a p zero) + size (subst b p zero) < size a + size b
    rcases h with h | h
    · exact Nat.add_lt_add_of_lt_of_le (size_subst_zero p a h) (size_subst p zero (by decide) b)
    · exact Nat.add_lt_add_of_le_of_lt (size_subst p zero (by decide) a) (size_subst_zero p b h)
  | param q, h => by
    simp only [Mentions] at h
    simp [subst, h, size]

/-- A substituted level takes only values the level took. -/
theorem undecided_subst {p : Nat} {v l : Lvl} (h : Undecided (subst l p v)) : Undecided l := by
  obtain ⟨⟨σ, h0⟩, ⟨τ, h1⟩⟩ := h
  rw [eval_subst] at h0 h1
  exact ⟨⟨_, h0⟩, ⟨_, h1⟩⟩

theorem splits_subst (p : Nat) (v : Lvl) (hv : splits v = 0) : (l : Lvl) → splits (subst l p v) ≤ splits l
  | zero => Nat.le_refl _
  | succ l => splits_subst p v hv l
  | max a b => Nat.le_trans (mkMax_le splits (fun _ => rfl) (fun _ _ => rfl) _ _)
      (Nat.add_le_add (splits_subst p v hv a) (splits_subst p v hv b))
  | imax a b => by
    refine Nat.le_trans (mkImax_le splits (fun _ => rfl) (fun _ _ => rfl) rfl _ _
      (by simp only [splits]; omega)) ?_
    simp only [splits]
    have ha := splits_subst p v hv a
    have hb := splits_subst p v hv b
    have hu : (if Undecided (subst b p v) then 1 else 0) ≤ if Undecided b then 1 else 0 := by
      by_cases h : Undecided (subst b p v)
      · simp [h, undecided_subst h]
      · simp [h]
    omega
  | param q => by
    simp only [subst]
    split
    · simp [hv, splits]
    · exact Nat.le_refl _

theorem maxPlus_mentions : (l : Lvl) → (m : MaxPlus) → l.maxPlus = .ok m → ∀ pk ∈ m.params, Mentions pk.1 l
  | zero, m, h, pk, hpk => by
    simp only [maxPlus, Except.ok.injEq] at h; subst h; cases hpk
  | succ l, m, h, pk, hpk => by
    simp only [maxPlus] at h
    cases hl : l.maxPlus with
    | error p => rw [hl] at h; cases h
    | ok ml =>
      rw [hl] at h
      cases h
      simp only [MaxPlus.plusOne, List.mem_map] at hpk
      obtain ⟨qk, hqk, e⟩ := hpk
      subst e
      exact maxPlus_mentions l ml hl qk hqk
  | max a b, m, h, pk, hpk => by
    simp only [maxPlus] at h
    cases ha : a.maxPlus with
    | error p => rw [ha] at h; cases h
    | ok ma =>
      cases hb : b.maxPlus with
      | error p => rw [ha, hb] at h; cases h
      | ok mb =>
        rw [ha, hb] at h
        cases h
        rcases List.mem_append.1 hpk with hpk | hpk
        · exact .inl (maxPlus_mentions a ma ha pk hpk)
        · exact .inr (maxPlus_mentions b mb hb pk hpk)
  | imax a b, m, h, pk, hpk => by
    simp only [maxPlus] at h
    cases hb : b.maxPlus with
    | error p => rw [hb] at h; cases h
    | ok mb =>
      rw [hb] at h
      simp only [bind, Except.bind] at h
      by_cases hz : mb.isZero = true
      · simp only [hz, ↓reduceIte] at h
        cases h; cases hpk
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hn : mb.isNonzero = true
        · simp only [hn, ↓reduceIte] at h
          cases ha : a.maxPlus with
          | error p => rw [ha] at h; cases h
          | ok ma =>
            rw [ha] at h
            cases h
            rcases List.mem_append.1 hpk with hpk | hpk
            · exact .inl (maxPlus_mentions a ma ha pk hpk)
            · exact .inr (maxPlus_mentions b mb hb pk hpk)
        · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
          cases hp : mb.params with
          | cons qk _ => rw [hp] at h; cases h
          | nil => rw [hp] at h; cases h; cases hpk
  | param p, m, h, pk, hpk => by
    simp only [maxPlus, Except.ok.injEq] at h
    subst h
    simp only [List.mem_singleton] at hpk
    subst hpk
    rfl

/-- The parameter chosen for a split is one of an undecided level's. -/
theorem minKey_of_params {m : MaxPlus} {pk : Nat × Nat} {rest : List (Nat × Nat)} (hp : m.params = pk :: rest) :
    ∃ qk ∈ m.params, minKey pk.1 rest = qk.1 := by
  rw [hp]
  rcases minKey_mem pk.1 rest with h | ⟨qk, hqk, h⟩
  · exact ⟨pk, List.mem_cons_self, h⟩
  · exact ⟨qk, List.mem_cons_of_mem _ hqk, h⟩

/-- Facts about the `imax` a split is chosen for. -/
theorem undecided_of_maxPlus {b : Lvl} {mb : MaxPlus} (hb : b.maxPlus = .ok mb) (hn : mb.isNonzero = false)
    {qk : Nat × Nat} (hqk : qk ∈ mb.params) :
    Undecided b ∧ ¬ Undecided (subst b qk.1 (succ (param qk.1))) := by
  simp only [MaxPlus.isNonzero, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false] at hn
  obtain ⟨hc, hk⟩ := hn
  refine ⟨⟨⟨fun _ => 0, ?_⟩, ⟨fun _ => 1, ?_⟩⟩, fun ⟨⟨σ, h0⟩, _⟩ => ?_⟩
  · rw [maxPlus_eval _ b mb hb]
    apply Nat.le_antisymm _ (Nat.zero_le _)
    rw [MaxPlus.eval_le_iff]
    refine ⟨by omega, fun pk hpk => ?_⟩
    have := hk pk hpk
    simp only [MaxPlus.term, decide_eq_true_eq] at this ⊢
    omega
  · rw [maxPlus_eval _ b mb hb]
    have := MaxPlus.le_eval_of_mem (fun _ => 1) mb hqk
    simp only [MaxPlus.term] at this
    omega
  · rw [eval_subst, maxPlus_eval _ b mb hb] at h0
    have := MaxPlus.le_eval_of_mem (update σ qk.1 (eval σ (succ (param qk.1)))) mb hqk
    simp only [MaxPlus.term, update, eval, ↓reduceIte] at this h0
    omega

/-- A parameter chosen for a split occurs, and sending it to `p + 1` decides
the `imax` it was chosen for. -/
theorem maxPlus_error : (l : Lvl) → (p : Nat) → l.maxPlus = .error p →
    Mentions p l ∧ splits (subst l p (succ (param p))) < splits l
  | zero, p, h => by simp [maxPlus] at h
  | param q, p, h => by simp [maxPlus] at h
  | succ l, p, h => by
    simp only [maxPlus] at h
    cases hl : l.maxPlus with
    | ok ml => rw [hl] at h; cases h
    | error q =>
      rw [hl] at h
      cases h
      exact maxPlus_error l p hl
  | max a b, p, h => by
    simp only [maxPlus] at h
    have hv : splits (succ (param p)) = 0 := rfl
    have bound := mkMax_le splits (fun _ => rfl) (fun _ _ => rfl)
      (subst a p (succ (param p))) (subst b p (succ (param p)))
    have ha' := splits_subst p _ hv a
    have hb' := splits_subst p _ hv b
    show Mentions p (max a b) ∧ splits (mkMax (subst a p (succ (param p))) (subst b p (succ (param p)))) <
      splits a + splits b
    cases ha : a.maxPlus with
    | error q =>
      rw [ha] at h; cases h
      have := maxPlus_error a p ha
      exact ⟨.inl this.1, by omega⟩
    | ok ma =>
      cases hb : b.maxPlus with
      | ok mb => rw [ha, hb] at h; cases h
      | error q =>
        rw [ha, hb] at h; cases h
        have := maxPlus_error b p hb
        exact ⟨.inr this.1, by omega⟩
  | imax a b, p, h => by
    simp only [maxPlus] at h
    have hv : splits (succ (param p)) = 0 := rfl
    have bound : splits (mkImax (subst a p (succ (param p))) (subst b p (succ (param p)))) ≤
        splits (imax (subst a p (succ (param p))) (subst b p (succ (param p)))) :=
      mkImax_le splits (fun _ => rfl) (fun _ _ => rfl) rfl _ _ (by simp only [splits]; omega)
    have hu : (if Undecided (subst b p (succ (param p))) then 1 else 0) ≤ if Undecided b then 1 else 0 := by
      by_cases h : Undecided (subst b p (succ (param p)))
      · simp [h, undecided_subst h]
      · simp [h]
    have ha' := splits_subst p _ hv a
    have hb' := splits_subst p _ hv b
    show Mentions p (imax a b) ∧ splits (mkImax (subst a p (succ (param p))) (subst b p (succ (param p)))) <
      splits a + splits b + if Undecided b then 1 else 0
    simp only [splits] at bound
    cases hb : b.maxPlus with
    | error q =>
      rw [hb] at h; cases h
      have := maxPlus_error b p hb
      exact ⟨.inr this.1, by omega⟩
    | ok mb =>
      rw [hb] at h
      simp only [bind, Except.bind] at h
      by_cases hz : mb.isZero = true
      · simp only [hz, ↓reduceIte] at h; cases h
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hn : mb.isNonzero = true
        · simp only [hn, ↓reduceIte] at h
          cases ha : a.maxPlus with
          | ok ma => rw [ha] at h; cases h
          | error q =>
            rw [ha] at h; cases h
            have := maxPlus_error a p ha
            exact ⟨.inl this.1, by omega⟩
        · have hn' : mb.isNonzero = false := by simpa using hn
          simp only [hn', Bool.false_eq_true, ↓reduceIte] at h
          cases hp : mb.params with
          | nil => rw [hp] at h; cases h
          | cons pk rest =>
            rw [hp] at h
            cases h
            obtain ⟨qk, hqk, e⟩ := minKey_of_params hp
            rw [e] at bound hu ha' hb' ⊢
            obtain ⟨hU, hU'⟩ := undecided_of_maxPlus hb hn' hqk
            simp only [hU, hU', ↓reduceIte] at bound hu ⊢
            exact ⟨.inr (maxPlus_mentions b mb hb qk hqk), by omega⟩

/-- Each branch of a split is smaller. -/
theorem measure_split {a b : Lvl} {p : Nat} (h : a.maxPlus = .error p ∨ b.maxPlus = .error p) :
    measure (a.subst p zero) (b.subst p zero) < measure a b ∧
      measure (a.subst p (succ (param p))) (b.subst p (succ (param p))) < measure a b := by
  have za := splits_subst p zero rfl a
  have zb := splits_subst p zero rfl b
  have sa := size_subst p (succ (param p)) (Nat.le_refl _) a
  have sb := size_subst p (succ (param p)) (Nat.le_refl _) b
  have sa0 := size_subst p zero (by decide) a
  have sb0 := size_subst p zero (by decide) b
  have ua := splits_subst p (succ (param p)) rfl a
  have ub := splits_subst p (succ (param p)) rfl b
  simp only [measure]
  rcases h with h | h
  · have := maxPlus_error a p h
    have := size_subst_zero p a this.1
    omega
  · have := maxPlus_error b p h
    have := size_subst_zero p b this.1
    omega

/-- `MaxPlus.leq` is exact: it answers yes whenever the inequality holds. -/
theorem MaxPlus.leq_complete {m m' : MaxPlus} (h : ∀ σ, m.eval σ ≤ m'.eval σ) : m.leq m' = true := by
  let C := m'.params.foldl (fun acc pk => Nat.max acc pk.2) m'.constant
  have hc : m'.constant ≤ C := MaxPlus.foldl_max_ge (fun pk => pk.2) _ _
  have hq : ∀ qj ∈ m'.params, qj.2 ≤ C := MaxPlus.foldl_max_mem (fun pk => pk.2) _ _
  simp only [MaxPlus.leq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    beq_iff_eq]
  refine ⟨?_, fun pk hpk => Classical.byContradiction fun hne => ?_⟩
  · refine Nat.le_trans (MaxPlus.constant_le_eval (fun _ => 0) m) (Nat.le_trans (h _) ?_)
    rw [MaxPlus.eval_le_iff]
    exact ⟨hc, fun qj hqj => by have := hq qj hqj; simp only [MaxPlus.term]; omega⟩
  · have lt : ∀ qj ∈ m'.params, qj.1 = pk.1 → qj.2 < pk.2 :=
      fun qj hq he => Nat.lt_of_not_le fun hk => hne ⟨qj, hq, he, hk⟩
    have up := Nat.le_trans (MaxPlus.le_eval_of_mem (update (fun _ => 0) pk.1 (C + 1)) m hpk) (h _)
    have down : m'.eval (update (fun _ => 0) pk.1 (C + 1)) ≤ C + pk.2 := by
      rw [MaxPlus.eval_le_iff]
      refine ⟨by omega, fun qj hqj => ?_⟩
      have := hq qj hqj
      simp only [MaxPlus.term, update]
      split
      · have := lt qj hqj (by assumption); omega
      · omega
    simp only [MaxPlus.term, update, ↓reduceIte] at up
    omega

/-- Completeness: with more fuel than `measure a b`, the comparison answers
yes whenever `a <= b` holds under every assignment. -/
theorem leq_complete : (n : Nat) → (a b : Lvl) → measure a b < n → (∀ σ, eval σ a ≤ eval σ b) →
    leq n a b = true
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, a, b, hn, h => by
    have split : ∀ p, (a.maxPlus = .error p ∨ b.maxPlus = .error p) →
        (leq n (a.subst p zero) (b.subst p zero) &&
          leq n (a.subst p (succ (param p))) (b.subst p (succ (param p)))) = true := fun p hp => by
      have := measure_split hp
      simp only [Bool.and_eq_true]
      constructor <;> apply leq_complete n _ _ (by omega) <;> intro σ <;> rw [eval_subst, eval_subst] <;> exact h _
    simp only [leq]
    split
    next ma mb ha hb =>
      exact MaxPlus.leq_complete fun σ => by rw [← maxPlus_eval σ a ma ha, ← maxPlus_eval σ b mb hb]; exact h σ
    next p ha => exact split p (.inl ha)
    next p _ hb => exact split p (.inr hb)

/-- Termination: past `measure a b`, more fuel changes nothing, so the
kernel's recursion, which has no fuel, is at most that deep. -/
theorem leq_fuel : (n k : Nat) → (a b : Lvl) → measure a b < n → measure a b < k → leq n a b = leq k a b
  | 0, _, _, _, hn, _ | _, 0, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, k + 1, a, b, hn, hk => by
    have split : ∀ p, (a.maxPlus = .error p ∨ b.maxPlus = .error p) →
        (leq n (a.subst p zero) (b.subst p zero) &&
          leq n (a.subst p (succ (param p))) (b.subst p (succ (param p)))) =
        (leq k (a.subst p zero) (b.subst p zero) &&
          leq k (a.subst p (succ (param p))) (b.subst p (succ (param p)))) := fun p hp => by
      have := measure_split hp
      rw [leq_fuel n k _ _ (by omega) (by omega), leq_fuel n k (a.subst p (succ (param p))) _ (by omega) (by omega)]
    simp only [leq]
    split
    next => rfl
    next p ha => exact split p (.inl ha)
    next p _ hb => exact split p (.inr hb)

-- Algorithm [Level comparison by case split]
/-- The comparison decides `<=` under every assignment. -/
theorem leq_iff (a b : Lvl) : leq (measure a b + 1) a b = true ↔ ∀ σ, eval σ a ≤ eval σ b :=
  ⟨leq_sound _ a b, leq_complete _ a b (Nat.lt_succ_self _)⟩

/-- `Level::is_nonzero`: one or more under every assignment, the level of data. -/
theorem nonzero_sound {n : Nat} {l : Lvl} (h : leq n (succ zero) l = true) (σ : Nat → Nat) :
    eval σ l ≠ 0 := by
  have := leq_sound n _ _ h σ; simp [eval] at this; omega

/-- `Level::is_zero`: zero under every assignment, the level of propositions. -/
theorem zero_sound {n : Nat} {l : Lvl} (h : leq n l zero = true) (σ : Nat → Nat) : eval σ l = 0 := by
  have := leq_sound n _ _ h σ; simp [eval] at this; omega

end Lvl
