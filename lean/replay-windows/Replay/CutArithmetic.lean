module
public import Replay.Induction
public import Mathlib.Algebra.Order.Ring.Defs

@[expose] public section

/-! Arithmetic of the common cut. The two name operations act on ambient
numbers. Closure on the cut follows from its exponential growth. -/
set_option autoImplicit false
open Filter
namespace Replay.Product.Family
open Upper
noncomputable section

variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}

structure Arithmetic (G : Family d) : Prop extends Rich G where
  plus : ∀ x y i, G.num (.app 17 [x,y]) i = G.num x i + G.num y i
  times : ∀ x y i, G.num (.app 18 [x,y]) i = G.num x i * G.num y i

def sumTick (x y : G.Tick) : G.Tick := stamp G.num (.app 17 [rep x,rep y])
def prodTick (x y : G.Tick) : G.Tick := stamp G.num (.app 18 [rep x,rep y])

theorem sumTick_eq (h : Arithmetic G) (x y : G.Tick) :
    ∀ᶠ i in U, coord (sumTick x y) i = coord x i + coord y i :=
  (coord_stamp G.num _).mono fun _ he => he.trans (h.plus _ _ _)

theorem prodTick_eq (h : Arithmetic G) (x y : G.Tick) :
    ∀ᶠ i in U, coord (prodTick x y) i = coord x i * coord y i :=
  (coord_stamp G.num _).mono fun _ he => he.trans (h.times _ _ _)

/-- Both summands are bounded by the same cut element m. The sum is
bounded by 2^(m+1), also in the cut. -/
theorem sumTick_mem (h : Arithmetic G) (hc : G.Cut I) (x y : Subtype I) :
    I (sumTick x.val y.val) := by
  let m := max x y
  have hx : x.val ≤ m.val := le_max_left x y
  have hy : y.val ≤ m.val := le_max_right x y
  apply hc.2.2.1 _ _ (hc.2.2.2.2 _ (successor_mem h.toRich hc m))
  apply loc_le.mpr
  apply ((sumTick_eq h x.val y.val).and ((G.exp_eq (successor m.val)).and
    ((successor_eq h.toRich m.val).and ((loc_le.mp hx).and (loc_le.mp hy))))).mono
  rintro i ⟨hs,he,hn,hx',hy'⟩
  rw [hs,he,hn,Nat.pow_succ]
  have := Nat.lt_two_pow_self (n := coord m.val i)
  omega

def addTime (h : Arithmetic G) (hc : G.Cut I) (x y : Subtype I) : Subtype I :=
  ⟨_,sumTick_mem h hc x y⟩

theorem addTime_eq (h : Arithmetic G) (hc : G.Cut I) (x y : Subtype I) :
    ∀ᶠ i in U, coord (addTime h hc x y).val i = coord x.val i + coord y.val i :=
  sumTick_eq h x.val y.val

/-- The product is bounded by 2^(x+y). -/
theorem prodTick_mem (h : Arithmetic G) (hc : G.Cut I) (x y : Subtype I) :
    I (prodTick x.val y.val) := by
  apply hc.2.2.1 _ _ (hc.2.2.2.2 _ (sumTick_mem h hc x y))
  apply loc_le.mpr
  apply ((prodTick_eq h x.val y.val).and ((G.exp_eq (sumTick x.val y.val)).and
    (sumTick_eq h x.val y.val))).mono
  rintro i ⟨hp,he,hs⟩
  rw [hp,he,hs,Nat.pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le

def mulTime (h : Arithmetic G) (hc : G.Cut I) (x y : Subtype I) : Subtype I :=
  ⟨_,prodTick_mem h hc x y⟩

theorem mulTime_eq (h : Arithmetic G) (hc : G.Cut I) (x y : Subtype I) :
    ∀ᶠ i in U, coord (mulTime h hc x y).val i = coord x.val i * coord y.val i :=
  prodTick_eq h x.val y.val

theorem beginning_eq (hc : G.Cut I) : ∀ᶠ i in U, coord (beginning hc).val i = 0 :=
  G.origin_eq

theorem nextTime_eq (h : Rich G) (hc : G.Cut I) (x : Subtype I) :
    ∀ᶠ i in U, coord (nextTime h hc x).val i = coord x.val i + 1 :=
  successor_eq h x.val

theorem time_eq {x y : Subtype I} :
    x = y ↔ ∀ᶠ i in U, coord x.val i = coord y.val i := by
  constructor
  · rintro rfl
    exact Eventually.of_forall fun _ => rfl
  · intro he
    exact Subtype.ext (le_antisymm (loc_le.mpr (he.mono fun _ e => e.le))
      (loc_le.mpr (he.mono fun _ e => e.ge)))

theorem nextTime_ne_beginning (h : Rich G) (hc : G.Cut I) (x : Subtype I) :
    nextTime h hc x ≠ beginning hc :=
  ne_of_gt (lt_of_le_of_lt (show beginning hc ≤ x from least _) (next_lt h hc x))

theorem nextTime_injective (h : Rich G) (hc : G.Cut I) :
    Function.Injective (nextTime h hc) := by
  intro x y he
  apply time_eq.mpr
  filter_upwards [nextTime_eq h hc x,nextTime_eq h hc y,time_eq.mp he] with i hx hy hi
  omega

theorem nextTime_le_iff (h : Rich G) (hc : G.Cut I) (x y : Subtype I) :
    nextTime h hc x ≤ y ↔ x < y := by
  constructor
  · exact fun he => lt_of_lt_of_le (next_lt h hc x) he
  · intro hx
    apply loc_le.mpr
    filter_upwards [nextTime_eq h hc x, loc_lt.mp hx] with i he hi
    exact he.le.trans hi

theorem addTime_next (h : Arithmetic G) (hc : G.Cut I) (x y : Subtype I) :
    addTime h hc x (nextTime h.toRich hc y) = nextTime h.toRich hc (addTime h hc x y) := by
  apply time_eq.mpr
  filter_upwards [addTime_eq h hc x (nextTime h.toRich hc y), nextTime_eq h.toRich hc y,
    nextTime_eq h.toRich hc (addTime h hc x y), addTime_eq h hc x y] with i ha hs ht hb
  omega

theorem mulTime_next (h : Arithmetic G) (hc : G.Cut I) (x y : Subtype I) :
    mulTime h hc x (nextTime h.toRich hc y) = addTime h hc (mulTime h hc x y) x := by
  apply time_eq.mpr
  filter_upwards [mulTime_eq h hc x (nextTime h.toRich hc y), nextTime_eq h.toRich hc y,
    addTime_eq h hc (mulTime h hc x y) x, mulTime_eq h hc x y] with i ha hs ht hb
  rw [ha,hs,ht,hb,Nat.mul_succ]

theorem addTime_zero (h : Arithmetic G) (hc : G.Cut I) (x : Subtype I) :
    addTime h hc x (beginning hc) = x := by
  apply time_eq.mpr
  filter_upwards [addTime_eq h hc x (beginning hc),beginning_eq hc] with i he hz
  rw [he,hz,Nat.add_zero]

theorem mulTime_zero (h : Arithmetic G) (hc : G.Cut I) (x : Subtype I) :
    mulTime h hc x (beginning hc) = beginning hc := by
  apply time_eq.mpr
  filter_upwards [mulTime_eq h hc x (beginning hc),beginning_eq hc] with i he hz
  rw [he,hz,Nat.mul_zero]

theorem addTime_comm (h : Arithmetic G) (hc : G.Cut I) (x y : Subtype I) :
    addTime h hc x y = addTime h hc y x := by
  apply time_eq.mpr
  filter_upwards [addTime_eq h hc x y,addTime_eq h hc y x] with i he hf
  rw [he,hf,Nat.add_comm]

theorem mulTime_comm (h : Arithmetic G) (hc : G.Cut I) (x y : Subtype I) :
    mulTime h hc x y = mulTime h hc y x := by
  apply time_eq.mpr
  filter_upwards [mulTime_eq h hc x y,mulTime_eq h hc y x] with i he hf
  rw [he,hf,Nat.mul_comm]

theorem mulTime_one (h : Arithmetic G) (hc : G.Cut I) (x : Subtype I) :
    mulTime h hc x (nextTime h.toRich hc (beginning hc)) = x := by
  rw [mulTime_next,mulTime_zero,addTime_comm,addTime_zero]

theorem addTime_one (h : Arithmetic G) (hc : G.Cut I) (x : Subtype I) :
    addTime h hc x (nextTime h.toRich hc (beginning hc)) = nextTime h.toRich hc x := by
  rw [addTime_next,addTime_zero]

theorem mulTime_add (h : Arithmetic G) (hc : G.Cut I) (x y z : Subtype I) :
    mulTime h hc x (addTime h hc y z) =
      addTime h hc (mulTime h hc x y) (mulTime h hc x z) := by
  apply time_eq.mpr
  filter_upwards [mulTime_eq h hc x (addTime h hc y z),addTime_eq h hc y z,
    addTime_eq h hc (mulTime h hc x y) (mulTime h hc x z),
    mulTime_eq h hc x y,mulTime_eq h hc x z] with i h1 h2 h3 h4 h5
  rw [h1,h2,h3,h4,h5,Nat.mul_add]

/-- Local structure, to be used via `letI := timeSemiring h hc`. -/
@[instance_reducible] def timeSemiring (h : Arithmetic G) (hc : G.Cut I) : CommSemiring (Subtype I) where
  zero := beginning hc
  one := nextTime h.toRich hc (beginning hc)
  add := addTime h hc
  mul := mulTime h hc
  nsmul := @nsmulRec _ ⟨beginning hc⟩ ⟨addTime h hc⟩
  add_assoc x y z := by
    apply time_eq.mpr
    filter_upwards [addTime_eq h hc (addTime h hc x y) z,addTime_eq h hc x y,
      addTime_eq h hc x (addTime h hc y z),addTime_eq h hc y z] with i h1 h2 h3 h4
    exact h1.trans (by rw [h2,Nat.add_assoc]; exact (h3.trans (by rw [h4])).symm)
  add_comm := addTime_comm h hc
  add_zero := addTime_zero h hc
  zero_add x := (addTime_comm h hc _ _).trans (addTime_zero h hc x)
  mul_assoc x y z := by
    apply time_eq.mpr
    filter_upwards [mulTime_eq h hc (mulTime h hc x y) z,mulTime_eq h hc x y,
      mulTime_eq h hc x (mulTime h hc y z),mulTime_eq h hc y z] with i h1 h2 h3 h4
    exact h1.trans (by rw [h2,Nat.mul_assoc]; exact (h3.trans (by rw [h4])).symm)
  mul_comm := mulTime_comm h hc
  mul_zero := mulTime_zero h hc
  zero_mul x := (mulTime_comm h hc _ _).trans (mulTime_zero h hc x)
  mul_one := mulTime_one h hc
  one_mul x := (mulTime_comm h hc _ _).trans (mulTime_one h hc x)
  left_distrib := mulTime_add h hc
  right_distrib x y z := by
    change mulTime h hc (addTime h hc x y) z =
      addTime h hc (mulTime h hc x z) (mulTime h hc y z)
    rw [mulTime_comm,mulTime_add,mulTime_comm h hc z x,mulTime_comm h hc z y]

theorem timeOrder (h : Arithmetic G) (hc : G.Cut I) :
    letI := timeSemiring h hc
    IsStrictOrderedRing (Subtype I) := by
  let _ := timeSemiring h hc
  have mono {x y z : Subtype I} (hx : 0 < x) (hy : y < z) : x * y < x * z := by
    change beginning hc < x at hx
    change mulTime h hc x y < mulTime h hc x z
    apply loc_lt.mpr
    filter_upwards [mulTime_eq h hc x y,mulTime_eq h hc x z,beginning_eq hc,
      loc_lt.mp hx,loc_lt.mp hy] with i h1 h2 h3 h4 h5
    rw [h1,h2]
    rw [h3] at h4
    exact Nat.mul_lt_mul_of_pos_left h5 h4
  exact {
    add_le_add_left := by
      intro x y hxy z
      change addTime h hc x z ≤ addTime h hc y z
      apply loc_le.mpr
      filter_upwards [addTime_eq h hc x z,addTime_eq h hc y z,loc_le.mp hxy] with i h1 h2 h3
      omega
    le_of_add_le_add_left := by
      intro x y z hxy
      change addTime h hc x y ≤ addTime h hc x z at hxy
      apply loc_le.mpr
      filter_upwards [addTime_eq h hc x y,addTime_eq h hc x z,loc_le.mp hxy] with i h1 h2 h3
      omega
    zero_le_one := (next_lt h.toRich hc (beginning hc)).le
    exists_pair_ne := ⟨_,_,ne_of_lt (next_lt h.toRich hc (beginning hc))⟩
    mul_lt_mul_of_pos_left := fun _ hx _ _ hy => mono hx hy
    mul_lt_mul_of_pos_right := fun x hx y z hy => by
      rw [mul_comm y x,mul_comm z x]
      exact mono hx hy
  }

end
end Replay.Product.Family
