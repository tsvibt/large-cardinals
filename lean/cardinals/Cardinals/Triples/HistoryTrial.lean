module

public import Cardinals.Triples.HistoryChoose

/-!
# One PA-coded sequence of installations with arbitrary height and reserve
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
variable (A : Trial V)

/-- The path x, the table of record arrays r and the numeral array d are
all codes in the original model. Trial parameters and compiler stay fixed. -/
structure Serial (N s m l D b T x r d : V) : Prop where
  baseCol : Column A.t A.H A.B
  bank : Ordered A N D b
  initial : Available A.t A.H A.h A.B T
  into : Edge A.t A.h T (zget x 0)
  path : Path A.t A.h (span A.h m l) x
  nums : ∀ k ≤ s, A.Number T k (zget d k)
  stage : ∀ i < m, OnTrial A N D b (pastAt A.h x i) (putAt A.h x i) (pastAt A.h x (i+1))
  records : ∀ i < m, Catalog A N D b (pastAt A.h x i) (putAt A.h x i) (zget r i)
  cuts : ∀ i < m, fenced A N D b x i (zget r i)

theorem serial_with (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m floor : V) (spare : V → V) :
    ∃ (A : Trial V) (D b T x r d : V), A.rel = R ∧ floor ≤ A.h ∧
      Serial A N s m (spare A.h) D b T x r d := by
  obtain ⟨M,D,b,U,T,W,Z,eq,high,baseCol,ok,tail⟩ :=
    reserve_in_model model R ar N s floor (fun h => tick h m + spare h)
  have chain : Chain M.t M.h (span M.h m (spare M.h)) W Z := by
    unfold span
    rw [← add_assoc,add_comm (tick M.h m),add_assoc]
    exact tail
  obtain ⟨x,path,first,_⟩ := chain
  have initial := ok.1.2.2.1
  have into : Edge M.t M.h T (zget x 0) := by
    rw [first]
    exact ok.1.2.2.2.2.2.1.edge
  have each := fun i hi => interval M ok.1.1 baseCol initial into path (i := i) hi
  obtain ⟨r,hr⟩ := several M each
  obtain ⟨d,hd⟩ := array_choice (n := s+1) (numbers_def M T)
    (fun i hi => ok.2.1 _ (lt_succ_iff_le.mp hi))
  exact ⟨M,D,b,T,x,r,d,eq,high,baseCol,ok.1.1,initial,into,path,
    fun k hk => hd k (lt_succ_iff_le.mpr hk),fun i hi => (each i hi).1,fun i hi => (hr i hi).1,fun i hi => (hr i hi).2⟩

theorem serial_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m floor l : V) :
    ∃ (A : Trial V) (D b T x r d : V), A.rel = R ∧ floor ≤ A.h ∧
      Serial A N s m l D b T x r d :=
  serial_with model R ar N s m floor (fun _ => l)

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
