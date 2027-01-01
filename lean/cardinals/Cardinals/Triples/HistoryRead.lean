module

public import Cardinals.Triples.HistoryLater

/-!
# Two actual readings on names together at the later column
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

def NamedAnswer (D b T x d P E i j u v : V) :=
  let S := putAt A.h x i
  let W := pastAt A.h x j
  let c := formulaOf P i
  let n := depthOf P i
  let p := atInstall A D x P E i
  let z := pairAtTime A T x d E S u v
  let a := labelOf E i
  let args := rowArgs A T x d E i j u v
  ¬Outside A.w (passLabel A S W a) (pairAtTime A T x d E W u v) ∧
    ¬Outside A.w a z ∧ ConsistentAt b c n S p z ∧
    (bit b 11 c n S p z → ¬A.rows.pos.K.holds S ⟪a,z⟫) ∧
    (bit b 12 c n S p z → ¬A.rows.pos.holds S ⟪a,z⟫) ∧
    Job.Agrees (bit b 11 c n S p z) (bit b 12 c n S p z)
      (A.rows.pos.holds W args) (A.rows.neg.holds W args)

theorem named_answer (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (run : Executed A D T x r d P m E)
    (ij : i < j) (jm : j ≤ m) (hu : validRef s i u) (hv : validRef s i v) :
    NamedAnswer A D b T x d P E i j u v := by
  have hi := ij.trans_le jm
  have codeOk := (req i hi).1
  have good := (run i hi).1
  obtain ⟨hz,left,right,lo⟩ := legal_pair A seqData req run hi hu hv
  have recT := simultaneous A seqData req run ij jm
  have ans := recT.2.2.2.2.2.2 _ hz left right lo
  have both := four A (seqData.stage i hi) codeOk.1 codeOk.2 good.1 good.2 hz left right
  rw [row_eq A seqData req run ij jm hu hv] at ans
  refine ⟨?_,lo,both,ans⟩
  simp only [Outside,pairAtTime,pi₁_pair,pi₂_pair]
  exact fun h => h.elim (common_lower A seqData req run ij jm hu)
    (common_lower A seqData req run ij jm hv)

structure Realization (s m D b T x r d P E : V) : Prop where
  full : Fulfilled A D b T x r d P m E
  parameters : ∀ i < m, ∀ k < width D (depthOf P i),
    item (atInstall A D x P E i) k =
      nameAt A T x d E (putAt A.h x i) (refAt P i k)
  readings : ∀ i j, i < j → j ≤ m → ∀ u v, validRef s i u → validRef s i v →
    NamedAnswer A D b T x d P E i j u v

theorem realize (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) : ∃ E, Realization A s m D b T x r d P E := by
  obtain ⟨E,all⟩ := fulfill A seqData req
  refine ⟨E,all,fun _ hi _ hk => installed_param A seqData req all.1 hi hk,?_⟩
  exact fun _ _ ij jm _ _ hu hv => named_answer A seqData req all.1 ij jm hu hv

theorem named_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m floor l : V) :
    ∃ (A : Trial V) (D b T x r d : V), A.rel = R ∧ floor ≤ A.h ∧
      Serial A N s m l D b T x r d ∧
      (∃ Z, Chain A.t A.h (cost A.h+1+l) (pastAt A.h x m) Z) ∧
      ∀ P, RequestsAt N s m D P → ∃ E, Realization A s m D b T x r d P E := by
  obtain ⟨M,D,b,T,x,r,d,eq,high,seqData⟩ := serial_in_model model R ar N s m floor l
  exact ⟨M,D,b,T,x,r,d,eq,high,seqData,room_after M seqData,fun _ req => realize M seqData req⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
