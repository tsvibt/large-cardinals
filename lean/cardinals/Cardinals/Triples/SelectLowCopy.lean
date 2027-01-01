module

public import Cardinals.Triples.SelectSteps

/-!
# Reading the existence of a subset copy below a fixed bound
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

variable {P : V → Prop} {A : Trial V} {F₀ : Page V} {C : Condition V m a}
    {ar : ℒₒᵣ-relation[V] Wire.rel} {t : V}

/-- Use the cutoff atom for the prospective copy. Its eventual membership
in a single collecting row follows from RangeRows. -/
def lowBody : V := qqAnd (underAt 0 2) (qqAll meetTest)
def lowCode : V := qqExs lowBody

theorem low_body_sf : IsSemiformula ℒₛₑₜ (1+1+1+1 : V) lowBody := by
  refine IsSemiformula.and.mpr ⟨under_form lt4slot lt24slot,?_⟩
  simpa using (test_sf (V := V))

theorem low_test_budget (bd : lowCode+(1+1+1) ≤ N) : meetTest+(1+1+1+1+1) ≤ N := by
  have b : lowBody+(1+1+1+1) ≤ N := bindBudget bd (by simp [lowCode])
  have al : qqAll meetTest+(1+1+1+1) ≤ N := subBudget b (by simp [lowBody])
  exact bindBudget al (by simp)

theorem Compositional.low_copy (sat : Compositional N P)
    (bd : lowCode+(1+1+1) ≤ N) (x y t : V) :
    P ⟪lowCode,1+1+1,copyArgs x y t⟫ ↔ ∃ z, interp P 0 z y ∧ Intersection P x t z := by
  have b : lowBody+(1+1+1+1) ≤ N := bindBudget bd (by simp [lowCode])
  have al : qqAll meetTest+(1+1+1+1) ≤ N := subBudget b (by simp [lowBody])
  have e : underAt 0 2+(1+1+1+1) ≤ N := subBudget b (by simp [lowBody])
  have h : IsSemiformula ℒₛₑₜ (1+1+1+1 : V) (qqAll meetTest) := by
    simpa using (test_sf (V := V))
  refine (sat.quantifiers.exs _ _ _ bd low_body_sf).trans (exists_congr fun z => ?_)
  refine (sat.booleans.conj _ _ _ _ b (under_form lt4slot lt24slot) h).trans
    (and_congr ?_ ?_)
  · rw [sat.under lt4slot lt24slot e,copyArgs,hd_addr,addr2]
  exact (sat.quantifiers.all _ _ _ al test_sf).trans
    (forall_congr' fun j => sat.test_iff (low_test_budget bd) x y t z j)

theorem under_mixed (hu : A.L.valid (point A.t T 0) u)
    (hv : A.L.valid (point A.t T 0) v) (pos : π₁ v ≠ base A.w) (h : under A.w u v) :
    Window.mixed A ⟪u,v⟫ := by
  right
  rw [pi₁_pair,pi₂_pair,Window.inside_iff A hu hv]
  have sh := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h hv pos
  let b : Labels (carrier A.w) := ⟨boundary v,((raw A).ordered.coherent A.t hv).1⟩
  have lt : A.t.table.lt (Window.topOf A hu) b :=
    fun e => h ((A.t.rep.le b (Window.topOf A hu)).mpr e)
  exact ⟨pos,A.t.table.lt_of_lt_of_le lt ((A.t.rep.le b _).mp sh.2.2.2.2.1)⟩

theorem Realized.low_meet (hx : x < a) (hy : y < a) (ht : t < a)
    (real : Realized Wire.rel ar N D (inside C meetCode (meetArgs hx hy ht) hx hy) P)
    (sat : Compositional N P) (room : probesFit N) (bd : hopCode+(0+1+1) ≤ N)
    (pos : ¬ Tagged P y) : interp P 0 a y := by
  have ha : a < a+1+0 := (lt_add_one a).trans_le le_self_add
  obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real 0 0 (0+1)
  have view : Seen P N (a+1+0) D b F₀ := eq
  have ent : Between M D m meetCode (meetArgs hx hy ht) x y F₀ := run.seen.2.2
  have upper := ent.high
  rw [ent.out] at upper
  apply (view.inside run Wire.has_forward room ha (hy.trans ha)).mpr
  exact under_mixed (run.names a ha).1 (run.names _ (hy.trans ha)).1
    (view.off_base run path sat bd (hy.trans ha) pos) upper

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
