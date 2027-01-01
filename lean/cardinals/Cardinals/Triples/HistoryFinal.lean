module

public import Cardinals.Triples.HistoryDistinct

/-!
# Reading the history through two ordinary arrays at the last column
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

def nameFrom (nums outs z : V) : V := open Classical in
  if π₁ z = 0 then zget nums (π₂ z) else zget outs (π₂ z)

def FinalNames (s m T x d E nums outs : V) :=
  (∀ k ≤ s, zget nums k = passLabel A T (pastAt A.h x m) (zget d k)) ∧
    ∀ i < m, zget outs i = output A x E i m

theorem final_names (s m T x d E : V) : ∃ nums outs, FinalNames A s m T x d E nums outs := by
  have := pass_all A
  have := put_def A.h x
  have := labelOf_def (V := V)
  have f : ℒₒᵣ-relation[V] (fun k y => y = passLabel A T (pastAt A.h x m) (zget d k)) := by
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₃.comp (F := passLabel A)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  have g : ℒₒᵣ-relation[V] (fun i y => y = output A x E i m) := by
    unfold output
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₃.comp (F := passLabel A)
    · apply DefinableFunction₁.comp (F := putAt A.h x); infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := labelOf) <;> infer_instance
  obtain ⟨nums,hn⟩ := array_choice (n := s+1) f (fun _ _ => ⟨_,rfl⟩)
  obtain ⟨outs,ho⟩ := array_choice (n := m) g (fun _ _ => ⟨_,rfl⟩)
  exact ⟨nums,outs,fun k hk => hn k (lt_succ_iff_le.mpr hk),ho⟩

theorem from_eq (arrays : FinalNames A s m T x d E u v) (hi : i ≤ m)
    (hz : validRef s i z) : nameFrom u v z = nameAt A T x d E (pastAt A.h x m) z := by
  unfold nameFrom nameAt
  rcases hz with ⟨eq,small⟩ | ⟨ne,lt⟩
  · rw [ite_eq_left eq,ite_eq_left eq]; exact arrays.1 _ small
  rw [ite_eq_right ne,ite_eq_right ne]
  exact arrays.2 _ (lt.trans_le hi)

end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
