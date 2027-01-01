module

public import Cardinals.Triples.RetainDecision

/-!
# A common list of transportable records for every internal request history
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

variable {P E nums outs s : V}

theorem last_tuple_def (D x P E m : V) : ℒₒᵣ-function₁ (lastTuple A D x P E · m) := by
  have := moveOld_def A D
  have := past_def A.h x
  have := put_def A.h x
  have := depthOf_def P
  have := tupleOf_def (V := V)
  unfold lastTuple atInstall
  apply DefinableFunction₄.comp (F := moveOld A D)
  · apply DefinableFunction₁.comp (F := putAt A.h x); infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := depthOf P); infer_instance
  apply DefinableFunction₄.comp (F := moveOld A D)
  · apply DefinableFunction₁.comp (F := pastAt A.h x); infer_instance
  · apply DefinableFunction₁.comp (F := putAt A.h x); infer_instance
  · apply DefinableFunction₁.comp (F := depthOf P); infer_instance
  apply DefinableFunction₂.comp (F := tupleOf) <;> infer_instance

theorem collect_records (seqData : Serial A N s m l D b T x r d)
    (req : RequestsAt N s m D P) (sol : Realization A s m D b T x r d P E)
    (arr : FinalNames A s m T x d E nums outs) :
    ∃ G, Ledger A D b P m (pastAt A.h x m) G ∧
      ∀ i < m, labelOf G i = zget outs i ∧ tupleOf G i = lastTuple A D x P E i m ∧
        ∀ j < width D (depthOf P i), item (tupleOf G i) j = nameFrom nums outs (refAt P i j) := by
  have := last_tuple_def A D x P E m
  have ar : ℒₒᵣ-relation[V] (fun i p => p = ⟪lastTuple A D x P E i m,zget outs i⟫) := by
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := fun j => lastTuple A D x P E j m); infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  obtain ⟨G,get⟩ := array_choice (n := m) ar (fun _ _ => ⟨_,rfl⟩)
  refine ⟨G,?_,?_⟩
  · intro i hi
    unfold tupleOf labelOf
    rw [get i hi,pi₁_pair,pi₂_pair]
    exact last_retained A seqData req sol.full.1 arr hi
  intro i hi
  unfold tupleOf labelOf
  rw [get i hi,pi₁_pair,pi₂_pair]
  exact ⟨rfl,rfl,fun _ hj => final_parameters A seqData req sol arr hi hj⟩

theorem ledger_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m floor l : V) :
    ∃ (A : Trial V) (D b T x r d W Z Y : V), A.rel = R ∧ floor ≤ A.h ∧
      Serial A N s m (cost A.h+1+l) D b T x r d ∧
      Available A.t A.H A.h A.B (pastAt A.h x m) ∧
      Chain A.t A.h (cost A.h+1) (pastAt A.h x m) W ∧
      Chain A.t A.h (cost A.h+1) W Z ∧ Chain A.t A.h l Z Y ∧
      ∀ P, RequestsAt N s m D P → ∃ E nums outs G,
        Realization A s m D b T x r d P E ∧ Fresh A s m D b T x d P E nums outs W ∧
        Ledger A D b P m (pastAt A.h x m) G ∧
        ∀ i < m, labelOf G i = zget outs i ∧ tupleOf G i = lastTuple A D x P E i m ∧
          ∀ j < width D (depthOf P i), item (tupleOf G i) j = nameFrom nums outs (refAt P i j) := by
  obtain ⟨M,D,b,T,x,r,d,W,Z,Y,eq,high,seqData,one,two,tail,each⟩ :=
    fresh_in_model model R ar N s m floor l
  refine ⟨M,D,b,T,x,r,d,W,Z,Y,eq,high,seqData,seqData.initial.next
    (input_edge M seqData le_rfl),one,two,tail,?_⟩
  intro P req
  obtain ⟨E,nums,outs,sol,all⟩ := each P req
  obtain ⟨G,held,same⟩ := collect_records M seqData req sol all.joint.arrays
  exact ⟨E,nums,outs,G,sol,all,held,same⟩

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
