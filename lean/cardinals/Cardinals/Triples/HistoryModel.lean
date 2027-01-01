module

public import Cardinals.Triples.HistoryCommon

/-!
# A common execution and simultaneous readings for any internal list of requests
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

variable {s C J I P Q E G R L Y' : V}

def Fulfilled (D b T x r d P m E : V) :=
  Executed A D T x r d P m E ∧
    ∀ i j, i < j → j ≤ m → answersAt A D b x P E i j

theorem fulfill (seqData : Serial A N s m l D b T x r d) (req : RequestsAt N s m D P) :
    ∃ E, Fulfilled A D b T x r d P m E := by
  obtain ⟨E,run⟩ := execute A seqData req
  exact ⟨E,run,fun _ _ ij jm => simultaneous A seqData req run ij jm⟩

/-- Choose the trial and all record arrays before seeing the request list.
Each request may use any earlier output. The same execution works for
every later reading column, including the last one. -/
theorem histories_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m floor l : V) :
    ∃ (A : Trial V) (D b T x r d : V), A.rel = R ∧ floor ≤ A.h ∧
      Serial A N s m l D b T x r d ∧
      (∃ Z, Chain A.t A.h (cost A.h+1+l) (pastAt A.h x m) Z) ∧
      ∀ P, RequestsAt N s m D P → ∃ E, Fulfilled A D b T x r d P m E := by
  obtain ⟨M,D,b,T,x,r,d,eq,high,seqData⟩ := serial_in_model model R ar N s m floor l
  exact ⟨M,D,b,T,x,r,d,eq,high,seqData,room_after M seqData,fun _ req => fulfill M seqData req⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
