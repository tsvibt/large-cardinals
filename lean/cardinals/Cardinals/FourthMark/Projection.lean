module

public import Cardinals.FourthMark.Simultaneous

/-! Limit starts and their representatives. Both coordinates are recorded by all
finite projections. The diagonal choice below realizes them simultaneously. -/

@[expose] public section
noncomputable section
namespace Cardinals.FourthMark
open Filter

abbrev Path := (h : ℕ) → Row h
abbrev Trace := ℕ → Finset ℕ
def Grows (T : Trace) := ∀ a : ℕ, ∃ h, a < (T h).card

variable {n k : ℕ} {s : Bool}

def clip (x : Row n) (h : ℕ) : Row h :=
  fun t j => if hj : j.val < n then x t ⟨j.val,hj⟩ else false

theorem agree_of_clip {x y : Row n} {h : ℕ} (eq : clip x h = clip y h) : Agree x y (2*h) := by
  intro t i le
  have hi : i.val < h := by unfold pos at le; split at le <;> omega
  simpa [clip,i.isLt] using congrFun (congrFun eq t) (⟨i.val,hi⟩ : Fin h)

namespace Series
variable (B : Series k s)

theorem row_limit (p : B.Query) (h : ℕ) :
    ∃ x : Row h, ∀ᶠ i in U, clip (p i).1 h = x :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)

theorem col_limit (p : B.Query) (h : ℕ) :
    ∃ T : Finset ℕ, ∀ᶠ i in U, through (p i).2.val h = T := by
  let W := (Finset.range (h+1)).powerset
  have e : ∀ᶠ i in U, ∃ T ∈ (W : Set (Finset ℕ)), through (p i).2.val h = T := by
    refine Eventually.of_forall fun i => ⟨_,?_,rfl⟩
    apply Finset.mem_powerset.mpr
    exact fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
  obtain ⟨T,_,ht⟩ := (Ultrafilter.eventually_exists_mem_iff W.finite_toSet).mp e
  exact ⟨T,ht⟩

def path (p : B.Query) : Path := fun h => Classical.choose (B.row_limit p h)
def trace (p : B.Query) : Trace := fun h => Classical.choose (B.col_limit p h)

theorem row_eq (p : B.Query) (h : ℕ) : ∀ᶠ i in U, clip (p i).1 h = B.path p h :=
  Classical.choose_spec (B.row_limit p h)

theorem col_eq (p : B.Query) (h : ℕ) : ∀ᶠ i in U, through (p i).2.val h = B.trace p h :=
  Classical.choose_spec (B.col_limit p h)

theorem same_path {p q : B.Query} (e : ∀ᶠ i in U, (p i).1 = (q i).1) :
    B.path p = B.path q := by
  funext h
  obtain ⟨i,ei,ep,eq⟩ := (e.and ((B.row_eq p h).and (B.row_eq q h))).exists
  rw [← ep, ← eq, ei]

def Near (x : Path) (T : Trace) (i h : ℕ) (q : Start k (B.dim i)) : Prop :=
  Source (B.fam i) q ∧ ∀ l ≤ h, clip q.1 l = x l ∧ through q.2.val l = T l

def Fiber (x : Path) (T : Trace) :=
  ∀ h, ∀ᶠ i in U, ∃ q, B.Near x T i h q

variable {B}

theorem Valid.fiber {p : B.Query} (hp : B.Valid p) : B.Fiber (B.path p) (B.trace p) := by
  intro h
  have e : ∀ᶠ i in U, ∀ l ∈ Finset.range (h+1),
      clip (p i).1 l = B.path p l ∧ through (p i).2.val l = B.trace p l :=
    (eventually_all_finset _).mpr fun l _ => (B.row_eq p l).and (B.col_eq p l)
  exact (Eventually.and hp e).mono fun i t =>
    ⟨p i,t.1.1,fun l le => t.2 l (Finset.mem_range.mpr (Nat.lt_succ_of_le le))⟩

theorem Fiber.represent {x : Path} {T : Trace} (mem : B.Fiber x T) :
    ∃ q : B.Query, ∀ h, ∀ᶠ i in U, B.Near x T i h (q i) := by
  classical
  let P := fun i h => ∃ q, B.Near x T i h q
  let m := fun i => Nat.findGreatest (P i) i
  have good (h : ℕ) : ∀ᶠ i in U, P i (m i) ∧ h ≤ m i := by
    have e : ∀ᶠ i in U, h ≤ i := (eventually_ge_atTop h).filter_mono Nat.hyperfilter_le_atTop
    exact (e.and (mem h)).mono fun i t =>
      ⟨Nat.findGreatest_spec t.1 t.2, Nat.le_findGreatest t.1 t.2⟩
  obtain ⟨q,hq⟩ := choose_stream (fun i => (fun _ _ => false, B.base i))
    (P := fun i z => B.Near x T i (m i) z) ((good 0).mono fun _ t => t.1)
  exact ⟨q, fun h => (hq.and (good h)).mono fun _ t =>
    ⟨t.1.1, fun l le => t.1.2 l (le.trans t.2.2)⟩⟩

theorem Fiber.mono {x : Path} {T : Trace} (mem : B.Fiber x T) {i j : ℕ} (le : i ≤ j) :
    T i ⊆ T j := by
  obtain ⟨_,q,_,hq⟩ := (mem j).exists
  rw [← (hq i le).2, ← (hq j le_rfl).2]
  intro z hz
  obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hm,hi.trans le⟩

theorem Fiber.stabilize {x : Path} {T : Trace} (mem : B.Fiber x T) (finite : ¬Grows T) :
    ∃ b, k ≤ b ∧ ∀ h ≥ b, T h = T b := by
  classical
  unfold Grows at finite
  push Not at finite
  obtain ⟨a,ha⟩ := finite
  let P := fun m => ∃ h, (T h).card = m
  have hit : P (Nat.findGreatest P a) := Nat.findGreatest_spec (ha 0) ⟨0,rfl⟩
  obtain ⟨l,hl⟩ := hit
  refine ⟨max k l, le_max_left _ _, fun h le => ?_⟩
  have upper : (T h).card ≤ Nat.findGreatest P a := Nat.le_findGreatest (ha h) ⟨h,rfl⟩
  rw [← hl] at upper
  exact (Finset.eq_of_subset_of_card_le (mem.mono le)
    (upper.trans (Finset.card_le_card (mem.mono (le_max_right k l))))).symm

end Series
end Cardinals.FourthMark
