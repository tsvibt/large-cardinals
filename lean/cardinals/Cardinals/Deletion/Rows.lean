module

public import Cardinals.Deletion.Family

/-! Basic list geometry. No row identity or deletion hypothesis is used here. -/

@[expose] public section

namespace Cardinals.Deletion.Family

variable {S : Family} {y i j k a : Nat}

theorem proper (h : i < d S y) : row S y i = (S y)[i]'h := by
  unfold row
  exact dite_eq_left h

@[simp] theorem peak (S : Family) (y : Nat) : row S y (d S y) = y := by
  simp [row, d]

theorem tail (h : d S y < i) : row S y i = c S y := by
  unfold row
  rw [dite_eq_right (show ¬ i < (S y).length from Nat.not_lt_of_ge (Nat.le_of_lt h)),
    ite_eq_right (by omega)]

theorem member (h : i < d S y) : row S y i ∈ S y := by
  rw [proper h]
  exact List.getElem_mem _

theorem before (h : i < c S y) : i ∈ S y := (scan_spec _ _).1 _ h

namespace Ordered

theorem missing (o : Ordered S y) : c S y ∉ S y := by
  intro h
  have e : c S y = y := (scan_spec (S y) y).2.resolve_right (fun hn => hn h)
  have := o.1 _ h
  omega

theorem strict (o : Ordered S y) (lt : i < j) (hj : j ≤ d S y) :
    row S y i < row S y j := by
  have hi : i < d S y := by omega
  by_cases e : j = d S y
  · rw [e, peak]
    exact o.1 _ (member hi)
  have h : j < d S y := by omega
  rw [proper hi, proper h]
  exact List.pairwise_iff_getElem.mp o.2 i j hi h lt

theorem extensive (o : Ordered S y) (hi : i ≤ d S y) : i ≤ row S y i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have := o.strict (show i < i+1 by omega) hi
    have := ih (by omega)
    omega

theorem size (o : Ordered S y) : d S y ≤ y := by
  have h := o.extensive (Nat.le_refl _)
  rwa [peak] at h

theorem initial (o : Ordered S y) (h : ∀ j ≤ i, j ∈ S y) :
    i < d S y ∧ row S y i = i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp (h i (Nat.le_refl _))
    change j < d S y at hj
    have e := (proper hj).trans hj'
    have jl := o.extensive (Nat.le_of_lt hj)
    by_cases eq : j = i
    · subst j; exact ⟨hj, e⟩
    have := (ih j (by omega) (fun t ht => h t (by omega))).2
    omega

theorem fix (o : Ordered S y) (h : i < c S y) : row S y i = i :=
  (o.initial fun _ hj => before (Nat.lt_of_le_of_lt hj h)).2

theorem cd (o : Ordered S y) : c S y ≤ d S y := by
  by_cases h : d S y < c S y
  · have := (o.initial (i := d S y) fun _ hj => before (Nat.lt_of_le_of_lt hj h)).1
    omega
  omega

theorem bound (o : Ordered S y) (i : Nat) : row S y i ≤ y := by
  by_cases h : i < d S y
  · exact Nat.le_of_lt (o.1 _ (member h))
  by_cases e : i = d S y
  · rw [e, peak]; exact Nat.le_refl _
  rw [tail (by omega : d S y < i)]
  exact Nat.le_trans o.cd o.size

theorem inactive (o : Ordered S y) (h : d S y = y) : c S y = y := by
  have down : ∀ n i, i + n = y → row S y i ≤ i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have e : i = d S y := by omega
      rw [e, peak, h]
      exact Nat.le_refl _
    | succ n ih =>
      intro i hi
      have := ih (i+1) (by omega)
      have := o.strict (show i < i+1 by omega) (by omega)
      omega
  have eq := Nat.le_antisymm (down (y - c S y) (c S y)
    (by have := o.cd; omega)) (o.extensive o.cd)
  have := o.cd
  by_cases e : c S y = y
  · exact e
  exact False.elim (o.missing (by
    have hm := member (by omega : c S y < d S y)
    rw [eq] at hm
    exact hm))

theorem diagonal (o : Ordered S y) : row S y y = c S y := by
  have := o.size
  by_cases e : d S y = y
  · exact (congrArg (row S y) e.symm).trans ((peak S y).trans (o.inactive e).symm)
  exact tail (by omega)

theorem uniquePeak (o : Ordered S y) (active : d S y < y) (h : row S y i = y) :
    i = d S y := by
  by_cases hi : i < d S y
  · have := o.1 _ (member hi)
    omega
  by_cases e : i = d S y
  · exact e
  have := o.cd
  rw [tail (by omega : d S y < i)] at h
  omega

end Ordered

def Good (S : Family) (y : Nat) : Prop :=
  c S y < d S y ∧ d S y < row S y (c S y)

theorem Trace.good (t : Trace S y k a) (o : Ordered S y) (ak : a < k) :
    c S y = a ∧ Good S y ∧ k < y := by
  have dk := t.1
  have e : c S y = a := by
    by_cases lt : c S y < a
    · exact False.elim (o.missing ((t.2 _ (by omega)).mpr lt))
    by_cases gt : a < c S y
    · have := (t.2 a (by omega)).mp (before gt)
      omega
    omega
  have h := o.extensive (i := c S y) (by omega)
  have b := o.bound (c S y)
  by_cases le : row S y (c S y) ≤ k
  · have := (t.2 _ le).mp (member (by omega : c S y < d S y))
    omega
  exact ⟨e, ⟨by omega, by omega⟩, by omega⟩

end Cardinals.Deletion.Family
