module

public import Init

/-! Increasing lists, simultaneous deletion, and finite restriction.
See increasing-lists/README.md, "The finite question" and
"From one infinite family to finite rounds". -/

@[expose] public section

namespace Cardinals.Deletion

/-- At most n successful membership tests, starting at zero. -/
def scan (s : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => let i := scan s n; if i ∈ s then i+1 else i

theorem scan_spec (s : List Nat) (n : Nat) :
    (∀ i < scan s n, i ∈ s) ∧ (scan s n = n ∨ scan s n ∉ s) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    simp only [scan]
    split <;> rename_i h
    · refine ⟨fun i hi => ?_, Or.inl (congrArg Nat.succ (ih.2.resolve_right (fun t => t h)))⟩
      by_cases e : i = scan s n
      · exact e.symm ▸ h
      exact ih.1 _ (by omega)
    · exact ⟨ih.1, Or.inr h⟩

/-- Only the rows through N are consulted in a finite instance. -/
abbrev Family := Nat → List Nat

namespace Family

variable (S : Family)

def d (y : Nat) := (S y).length
def c (y : Nat) := scan (S y) y
def row (y i : Nat) :=
  if h : i < (S y).length then (S y)[i] else if i = d S y then y else c S y

def Ordered (y : Nat) : Prop :=
  (∀ x ∈ S y, x < y) ∧ (S y).Pairwise (· < ·)

def Law (y : Nat) : Prop :=
  ∀ x z, x < d S y → z < d S y →
    row S y (row S x z) = row S (row S y x) (row S y z)

def Valid (N : Nat) : Prop := ∀ y ≤ N, Ordered S y ∧ Law S y

def Trace (y k a : Nat) : Prop :=
  d S y = k ∧ ∀ i ≤ k, (i ∈ S y ↔ i < a)

/-- Both k and every witness must survive the very same preceding round. -/
def Survives (N : Nat) : Nat → Nat → Prop
  | 0, k => 0 < k ∧ k ≤ N
  | r+1, k => Survives N r k ∧
      ∀ a ≤ k, ∃ y, Survives N r y ∧ Trace S y k a

theorem bounds {N r k : Nat} (h : Survives S N r k) : 0 < k ∧ k ≤ N := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih h.1

theorem enlarge {N M r k : Nat} (le : N ≤ M) (h : Survives S N r k) :
    Survives S M r k := by
  induction r generalizing k with
  | zero => exact ⟨h.1, Nat.le_trans h.2 le⟩
  | succ r ih =>
    refine ⟨ih h.1, fun a ha => ?_⟩
    obtain ⟨y, hy, ht⟩ := h.2 a ha
    exact ⟨y, ih hy, ht⟩

end Family

open Family

def D : Prop := ∀ r : Nat, ∃ (N : Nat) (S : Family) (k : Nat),
  Valid S N ∧ Survives S N r k

def InfiniteFamily : Prop := ∃ S : Family,
  (∀ y, Ordered S y ∧ Law S y) ∧
  ∀ k, 0 < k → ∀ a ≤ k, ∃ y, 0 < y ∧ Trace S y k a

theorem commonBound {P : Nat → Nat → Prop}
    (up : ∀ i n m, n ≤ m → P i n → P i m)
    (k : Nat) (h : ∀ i ≤ k, ∃ n, P i n) : ∃ n, ∀ i ≤ k, P i n := by
  induction k with
  | zero =>
    obtain ⟨n, hn⟩ := h 0 (by omega)
    exact ⟨n, fun i hi => (Nat.eq_zero_of_le_zero hi).symm ▸ hn⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨n, hn⟩ := h (k+1) (by omega)
    refine ⟨max m n, fun i hi => ?_⟩
    by_cases e : i = k+1
    · subst i; exact up _ n _ (by omega) hn
    exact up _ m _ (by omega) (hm i (by omega))

theorem finitePrefix {S : Family}
    (supply : ∀ k, 0 < k → ∀ a ≤ k, ∃ y, 0 < y ∧ Trace S y k a)
    (r k : Nat) (hk : 0 < k) : ∃ N, Survives S N r k := by
  induction r generalizing k with
  | zero => exact ⟨k, hk, Nat.le_refl k⟩
  | succ r ih =>
    obtain ⟨m, hm⟩ := ih k hk
    obtain ⟨n, hn⟩ := commonBound
      (P := fun a N => ∃ y, Survives S N r y ∧ Trace S y k a)
      (fun _ _ _ le ⟨y, hy, ht⟩ => ⟨y, enlarge S le hy, ht⟩) k (by
        intro a ha
        obtain ⟨y, hy, ht⟩ := supply k hk a ha
        obtain ⟨N, hN⟩ := ih y hy
        exact ⟨N, y, hN, ht⟩)
    refine ⟨max m n, enlarge S (by omega) hm, fun a ha => ?_⟩
    obtain ⟨y, hy, ht⟩ := hn a ha
    exact ⟨y, enlarge S (by omega) hy, ht⟩

theorem infinite_to_D : InfiniteFamily → D := by
  rintro ⟨S, valid, supply⟩ r
  obtain ⟨N, hN⟩ := finitePrefix supply r 1 (by decide)
  exact ⟨N, S, 1, fun y _ => valid y, hN⟩

end Cardinals.Deletion
