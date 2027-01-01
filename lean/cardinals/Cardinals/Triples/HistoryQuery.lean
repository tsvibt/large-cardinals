module

public import Cardinals.Triples.HistoryCoherence

/-!
# Previous outputs may occupy either query slot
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

def pairAtTime (T x d E S u v : V) :=
  ⟪nameAt A T x d E S u,nameAt A T x d E S v⟫

theorem legal_pair (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (hi : i < m) (hu : validRef s i u) (hv : validRef s i v) :
    let S := putAt A.h x i
    let z := pairAtTime A T x d E S u v
    A.K.valid (point A.t S 0) z ∧ A.E.holds S (π₁ z) ∧ A.E.holds S (π₂ z) ∧
      ¬Outside A.w (labelOf E i) z := by
  obtain ⟨l,lo⟩ := query_ok A seqData req run hi hu
  obtain ⟨g,go⟩ := query_ok A seqData req run hi hv
  refine ⟨(A.L.prod_valid A.L _ _ _).mpr ⟨l.1,g.1⟩,?_,?_,?_⟩
  · simp only [pairAtTime,pi₁_pair]; exact l.2
  · simp only [pairAtTime,pi₂_pair]; exact g.2
  simp only [Outside,pairAtTime,pi₁_pair,pi₂_pair]
  exact fun h => h.elim lo go

def rowArgs (T x d E i j u v : V) :=
  ⟪passLabel A (putAt A.h x i) (pastAt A.h x j) (labelOf E i),
    pairAtTime A T x d E (pastAt A.h x j) u v⟫

theorem row_eq (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (ij : i < j) (jm : j ≤ m) (hu : validRef s i u) (hv : validRef s i v) :
    later A (putAt A.h x i) (pastAt A.h x j) (labelOf E i)
      (pairAtTime A T x d E (putAt A.h x i) u v) = rowArgs A T x d E i j u v := by
  let S := putAt A.h x i
  let W := pastAt A.h x j
  have eq (a b : V) : A.K.extend (point A.t S 0) (point A.t W 0) ⟪a,b⟫ =
      ⟪passLabel A S W a,passLabel A S W b⟫ := by
    change ⟪passLabel A S W (π₁ ⟪a,b⟫),passLabel A S W (π₂ ⟪a,b⟫)⟫ = _
    rw [pi₁_pair,pi₂_pair]
  unfold later rowArgs pairAtTime
  rw [eq,query_pass A seqData req run ij jm hu,query_pass A seqData req run ij jm hv,passLabel]

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
