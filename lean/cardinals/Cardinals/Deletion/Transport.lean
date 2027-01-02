module

public import Cardinals.Deletion.Rows

/-! Proper-input transport and depth, including inactive inner rows. -/

@[expose] public section

namespace Cardinals.Deletion.Family

variable {S : Family} {N y x : Nat}

def depth (S : Family) (x : Nat) : Nat :=
  if h : d S x < x then depth S (d S x) + 1 else 0
termination_by x

theorem depth_step (h : d S x < x) : depth S x = depth S (d S x) + 1 := by
  rw [depth, dite_eq_left h]

theorem depth_stop (h : d S x = x) : depth S x = 0 := by
  rw [depth, dite_eq_right (by omega)]

namespace Valid

theorem inner (V : Valid S N) (hy : y ≤ N) (hx : x < d S y) : x ≤ N :=
  Nat.le_trans (Nat.le_of_lt hx) (Nat.le_trans (V y hy).1.size hy)

theorem output (V : Valid S N) (hy : y ≤ N) (i : Nat) : row S y i ≤ N :=
  Nat.le_trans ((V y hy).1.bound i) hy

theorem transport_c (V : Valid S N) (hy : y ≤ N) (hx : x < d S y) :
    c S (row S y x) = row S y (c S x) := by
  rw [← (V _ (V.output hy x)).1.diagonal, ← (V y hy).2 x x hx hx,
    (V _ (V.inner hy hx)).1.diagonal]

theorem active (V : Valid S N) (hy : y ≤ N) (hx : x < d S y)
    (a : d S x < x) : d S (row S y x) < row S y x := by
  have H := (V _ (V.output hy x)).1
  have t := V.transport_c hy hx
  have lt := (V y hy).1.strict (Nat.lt_of_le_of_lt (V _ (V.inner hy hx)).1.cd a)
    (Nat.le_of_lt hx)
  by_cases e : d S (row S y x) = row S y x
  · have := H.inactive e
    omega
  have := H.size
  omega

theorem transport_d (V : Valid S N) (hy : y ≤ N) (hx : x < d S y) :
    d S (row S y x) = row S y (d S x) := by
  have X := (V _ (V.inner hy hx)).1
  have H := (V _ (V.output hy x)).1
  by_cases e : d S x = x
  · have t := V.transport_c hy hx
    rw [X.inactive e] at t
    have := H.cd
    have := H.size
    rw [e]; omega
  have a : d S x < x := Nat.lt_of_le_of_ne X.size e
  have law := (V y hy).2 x (d S x) hx (Nat.lt_trans a hx)
  rw [peak] at law
  exact (H.uniquePeak (V.active hy hx a) law.symm).symm

theorem transport_good (V : Valid S N) (hy : y ≤ N) (hx : x < d S y)
    (g : Good S x) : Good S (row S y x) := by
  have X := (V _ (V.inner hy hx)).1
  have Y := (V y hy).1
  have dx := Nat.lt_of_le_of_lt X.size hx
  unfold Good
  rw [V.transport_c hy hx, V.transport_d hy hx,
    ← (V y hy).2 x _ hx (Nat.lt_trans g.1 dx)]
  exact ⟨Y.strict g.1 (Nat.le_of_lt dx),
    Y.strict g.2 (Nat.le_trans (X.bound _) (Nat.le_of_lt hx))⟩

theorem transport_depth (V : Valid S N) (hy : y ≤ N) (hx : x < d S y) :
    depth S (row S y x) = depth S x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have t := V.transport_d hy hx
    by_cases e : d S x = x
    · rw [e] at t
      rw [depth_stop t, depth_stop e]
    have a := Nat.lt_of_le_of_ne (V _ (V.inner hy hx)).1.size e
    rw [depth_step (V.active hy hx a), depth_step a, t, ih _ a (Nat.lt_trans a hx)]

end Valid

end Cardinals.Deletion.Family
