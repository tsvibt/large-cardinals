module

public import Cardinals.Triples.PowerExtend
public import Cardinals.Triples.ClauseTransitivity

/-!
# A bounded sentence for all intersections with one fixed object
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

variable {P : V → Prop}

def meetCode : V := qqAnd (edgeAt 0 4) (edgeAt 0 2)
def meetTest : V := equivCode (edgeAt 0 1) meetCode
def copyBody : V := qqAnd (edgeAt 0 2) (qqAll meetTest)
def copyCode : V := qqExs copyBody
def collectCode : V := qqExs (qqAll copyCode)

def Intersection (P : V → Prop) (x t z : V) :=
  ∀ j, interp P 1 j z ↔ interp P 1 j x ∧ interp P 1 j t

def Collect (P : V → Prop) (x y : V) :=
  ∀ t, ∃ z, interp P 1 z y ∧ Intersection P x t z

def Collectors (P : V → Prop) :=
  ∀ x l, ∃ y ≥ l, Collect P x y

theorem lt45slot : (4 : V) < 1+1+1+1+1 := by
  rw [show (1+1+1+1+1 : V) = 5 by norm_num]; exact Syntax.lt4
theorem lt25slot : (2 : V) < 1+1+1+1+1 := (Syntax.lt2.trans Syntax.lt3).trans lt45slot
theorem lt15slot : (1 : V) < 1+1+1+1+1 := Syntax.lt1.trans lt25slot
theorem lt5slot : (0 : V) < 1+1+1+1+1 := Syntax.lt0.trans lt15slot
theorem lt24slot : (2 : V) < 1+1+1+1 := by
  rw [show (1+1+1+1 : V) = 4 by norm_num]; exact Syntax.lt2.trans Syntax.lt3
theorem lt4slot : (0 : V) < 1+1+1+1 := (Syntax.lt0.trans Syntax.lt1).trans lt24slot

theorem meet_sf : IsSemiformula ℒₛₑₜ (1+1+1+1+1 : V) meetCode :=
  IsSemiformula.and.mpr ⟨edge_form lt5slot lt45slot,edge_form lt5slot lt25slot⟩

theorem test_sf : IsSemiformula ℒₛₑₜ (1+1+1+1+1 : V) meetTest :=
  equiv_form (edge_form lt5slot lt15slot) meet_sf

theorem copy_body_sf : IsSemiformula ℒₛₑₜ (1+1+1+1 : V) copyBody := by
  refine IsSemiformula.and.mpr ⟨edge_form lt4slot lt24slot,?_⟩
  simpa using (test_sf (V := V))

theorem copy_sf : IsSemiformula ℒₛₑₜ (1+1+1 : V) copyCode := by
  simpa [copyCode] using (copy_body_sf (V := V))

theorem collect_sf : IsSemiformula ℒₛₑₜ (1 : V) collectCode := by
  simpa [collectCode] using (copy_sf (V := V))

theorem copy_bound (bd : collectCode+1 ≤ N) : copyCode+(1+1+1) ≤ N :=
  bindBudget (bindBudget bd (show qqAll copyCode < collectCode by simp [collectCode])) (by simp)

theorem test_bound (bd : copyCode+(1+1+1) ≤ N) : meetTest+(1+1+1+1+1) ≤ N := by
  have body : copyBody+(1+1+1+1) ≤ N := bindBudget bd (by simp [copyCode])
  have al : qqAll meetTest+(1+1+1+1) ≤ N := subBudget body (by simp [copyBody])
  exact bindBudget al (by simp)

theorem meet_bound (bd : meetTest+(1+1+1+1+1) ≤ N) : meetCode+(1+1+1+1+1) ≤ N := by
  have h : qqOr (neg ℒₛₑₜ (edgeAt 0 1)) meetCode+(1+1+1+1+1) ≤ N :=
    subBudget bd (by simp [meetTest,equivCode])
  exact subBudget h (by simp)

def copyArgs (x y t : V) := prepend t (prepend y (prepend x 0))

theorem Compositional.meet_iff (sat : Compositional N P)
    (bd : meetCode+(1+1+1+1+1) ≤ N) (x y t z j : V) :
    P ⟪meetCode,1+1+1+1+1,prepend j (prepend z (copyArgs x y t))⟫ ↔
      interp P 1 j x ∧ interp P 1 j t := by
  have sf := IsSemiformula.and.mp (show IsSemiformula ℒₛₑₜ (1+1+1+1+1 : V)
    (qqAnd (edgeAt 0 4) (edgeAt 0 2)) from meet_sf)
  have ep : zget (prepend j (prepend z (copyArgs x y t))) 4 = x := by
    rw [show (4 : V) = 2+1+1 by norm_num,tl_addr,tl_addr,copyArgs,addr2]
  unfold meetCode at bd ⊢
  rw [sat.booleans.conj _ _ _ _ bd sf.1 sf.2,
    sat.edge (i := 0) (j := 4) (n := 1+1+1+1+1) lt5slot lt45slot
      (subBudget bd (by simp)),
    sat.edge (i := 0) (j := 2) (n := 1+1+1+1+1) lt5slot lt25slot
      (subBudget bd (by simp)),ep,copyArgs,hd_addr,addr2]

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
