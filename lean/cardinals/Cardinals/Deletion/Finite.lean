module

public import Cardinals.Deletion.Reduction

/-! Locality of the finite tests, a bounded presentation of D, and
domain checks for partial application in the jump laws. -/

@[expose] public section

namespace Cardinals.Deletion

namespace System

variable {J : System} {f g h i : Nat}

theorem product_iff : (∃ z, J.Product f g z) ↔ J.Eligible f g :=
  ⟨fun ⟨_, p⟩ => p.1, fun e => ⟨_, e, rfl⟩⟩

theorem product_unique (p : J.Product f g h) (p' : J.Product f g i) : h = i :=
  p.2.symm.trans p'.2

/-- All inputs to the parameter and square equations are in the
indicated prefixes. In particular, the copied square includes the peak. -/
theorem Laws.domains (L : J.Laws) (p : J.Product f g h) (hi : J.Input g i) :
    J.Input f (J.c g) ∧ J.Input f (J.A g) ∧ J.Input f (J.B g) ∧
    J.Input f i ∧ J.Input f (J.act g i) ∧ J.Input h (J.act f i) := by
  obtain ⟨e, rfl⟩ := p
  have F := L.jump _ e.1
  have G := L.jump _ e.2.1
  have dom : J.Input f (J.A g) := ⟨G.last, Nat.le_of_lt (Nat.lt_trans G.up e.2.2)⟩
  have inp : J.Input f i := ⟨hi.1, Nat.le_trans hi.2 dom.2⟩
  have last := G.closed _ ⟨G.last, Nat.le_refl _⟩
  rw [G.top] at last
  refine ⟨⟨G.crit.1, Nat.le_trans G.crit.2 dom.2⟩, dom, ⟨last, Nat.le_of_lt e.2.2⟩,
    inp, ⟨G.closed _ hi, ?_⟩, F.closed _ inp, ?_⟩
  · apply Nat.le_trans _ (Nat.le_of_lt e.2.2)
    rw [← G.top]
    by_cases eq : i = J.A g
    · rw [eq]; exact Nat.le_refl _
    exact Nat.le_of_lt (G.strict _ _ hi ⟨G.last, Nat.le_refl _⟩ (Nat.lt_of_le_of_ne hi.2 eq))
  · rw [(L.copy _ _ e).last]
    by_cases eq : i = J.A g
    · rw [eq]; exact Nat.le_refl _
    exact Nat.le_of_lt (F.strict _ _ inp dom (Nat.lt_of_le_of_ne hi.2 eq))

end System

namespace Family

variable {S T : Family} {N r k : Nat}

theorem Valid.transfer (V : Valid S N) (same : ∀ i ≤ N, S i = T i) : Valid T N := by
  have rows : ∀ i ≤ N, row T i = row S i := by
    intro i hi
    funext x
    exact congrArg (fun s : List Nat => if h : x < s.length then s[x]
      else if x = s.length then i else scan s i) (same i hi).symm
  intro y hy
  refine ⟨by unfold Ordered; rw [← same y hy]; exact (V y hy).1, ?_⟩
  intro x z hx hz
  have eq : d T y = d S y := congrArg List.length (same y hy).symm
  rw [eq] at hx hz
  rw [rows y hy, rows x (V.inner hy hx), rows _ (V.output hy x)]
  exact (V y hy).2 x z hx hz

theorem transfer (same : ∀ i ≤ N, S i = T i) (h : Survives S N r k) :
    Survives T N r k := by
  induction r generalizing k with
  | zero => exact h
  | succ r ih =>
    refine ⟨ih h.1, fun a ha => ?_⟩
    obtain ⟨y, sy, ty⟩ := h.2 a ha
    refine ⟨y, ih sy, ?_⟩
    unfold Trace d
    rw [← same y (bounds S sy).2]
    exact ty

/-- Same test with explicitly bounded witness search. -/
def test (S : Family) (N : Nat) : Nat → Nat → Prop
  | 0, k => 0 < k ∧ k ≤ N
  | r+1, k => test S N r k ∧ ∀ a ≤ k, ∃ y, y ≤ N ∧ test S N r y ∧ Trace S y k a

instance (S : Family) (y b a : Nat) : Decidable (Trace S y b a) := by
  unfold Trace; infer_instance

instance instTest (S : Family) (N r k : Nat) : Decidable (test S N r k) :=
  match r with
  | 0 => inferInstanceAs (Decidable (0 < k ∧ k ≤ N))
  | r+1 =>
    letI : DecidablePred (test S N r) := instTest S N r
    inferInstanceAs (Decidable (test S N r k ∧
      ∀ a ≤ k, ∃ y, y ≤ N ∧ test S N r y ∧ Trace S y k a))

theorem test_iff : test S N r k ↔ Survives S N r k := by
  induction r generalizing k with
  | zero => exact Iff.rfl
  | succ r ih =>
    constructor
    · rintro ⟨b, a⟩
      refine ⟨ih.mp b, fun i hi => ?_⟩
      obtain ⟨y, _, sy, ty⟩ := a i hi
      exact ⟨y, ih.mp sy, ty⟩
    · rintro ⟨b, a⟩
      refine ⟨ih.mpr b, fun i hi => ?_⟩
      obtain ⟨y, sy, ty⟩ := a i hi
      exact ⟨y, (bounds S sy).2, ih.mpr sy, ty⟩

instance (S : Family) (N : Nat) : Decidable (Valid S N) := by
  haveI : ∀ y, Decidable (Law S y) := fun y =>
    decidable_of_iff (∀ x < d S y, ∀ z < d S y,
      row S y (row S x z) = row S (row S y x) (row S y z))
      ⟨fun h x z hx hz => h x hx z hz, fun h x hx z hz => h x z hx hz⟩
  unfold Valid Ordered
  infer_instance

def extend (T : Fin (N+1) → List Nat) : Family :=
  fun i => if h : i ≤ N then T ⟨i, Nat.lt_succ_of_le h⟩ else []

def Accept (T : Fin (N+1) → List Nat) (r : Nat) : Prop :=
  Valid (extend T) N ∧ ∃ k, k ≤ N ∧ test (extend T) N r k

instance (T : Fin (N+1) → List Nat) (r : Nat) : Decidable (Accept T r) := by
  unfold Accept; infer_instance

end Family

open Family

theorem D_iff_finite : D ↔ ∀ r : Nat, ∃ (N : Nat) (T : Fin (N+1) → List Nat), Accept T r := by
  constructor
  · intro h r
    obtain ⟨N, S, k, V, s⟩ := h r
    let T : Fin (N+1) → List Nat := fun i => S i.val
    have eq : ∀ i ≤ N, S i = extend T i := fun i hi => by simp [extend, hi, T]
    exact ⟨N, T, V.transfer eq, k, (bounds S s).2, test_iff.mpr (transfer eq s)⟩
  · intro h r
    obtain ⟨N, T, V, k, _, s⟩ := h r
    exact ⟨N, extend T, k, V, test_iff.mp s⟩

end Cardinals.Deletion
