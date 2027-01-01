module

public import Cardinals.Triples.CapAgreement

/-!
# An arithmetic description of the paired anchors at a fixed trial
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

namespace Window
variable {s C J I P Q E G R L O : V}

def sendsCode (k f S O : V) :=
  ∀ i ≤ A.h, ties false (graph A.w) (unit A.w)
    (run k (graph A.w) f (coord A.t S i)) (coord A.t O i)

theorem sends_code (g : Word A) :
    sendsCode A g.length g.code S O ↔ g.Sends A.h S O :=
  ⟨fun h i hi => (A.t.rep.tied (g.fn (point A.t S i)) (point A.t O i)).mp (h i hi),
   fun h i hi => (A.t.rep.tied (g.fn (point A.t S i)) (point A.t O i)).mpr (h i hi)⟩

theorem sends_def : ℒₒᵣ-relation₄ (sendsCode A) := by
  unfold sendsCode
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel₄.comp (P := ties false)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₄.comp (F := run)
    · infer_instance
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
  apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance

theorem marks_def : ℒₒᵣ-relation₃ (Marks A) := by
  have := usable_def A
  have ar : ℒₒᵣ-relation₃ (fun T S a => usable A T a ∧ π₁ a ≠ base A.w ∧
      ∀ i ≤ 5, level A.w (coord A.t S i) (coord A.t (Cell.spine a) i)) := by
    apply Definable.and
    · apply DefinableRel.comp (P := usable A) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₁.comp (F := pi₁);infer_instance
      infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinableRel₃.comp (P := level)
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord A.t) <;> infer_instance
    apply DefinableFunction₂.comp (F := coord A.t)
    · apply DefinableFunction₁.comp (F := Cell.spine);infer_instance
    infer_instance
  apply ar.of_iff
  intro v
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun i => imp_congr Iff.rfl ?_))
  exact (A.t.rep.tied (point A.t (v 1) i) (point A.t (Cell.spine (v 2)) i)).symm

def pairedCode (T a d : V) :=
  Column A.t A.H A.B ∧ ∃ S O U p k f,
    Available A.t A.H A.h A.B S ∧ Edge A.t A.h S O ∧ Edge A.t A.h O T ∧
    Edge A.t A.h U T ∧ Allowed A.t (point A.t A.B A.H) k f ∧
    Fixes A.w (code A.w k f) (coord A.t S 0) ∧ sendsCode A k f O U ∧
    A.L.valid (coord A.t O 0) p ∧ Marks A T S a ∧ Marks A T O d ∧
    a = transferLabel A O T 0 0 p ∧ d = transferLabel A O T k f p

theorem paired_iff : pairedCode A T a d ↔ Paired A T a d := by
  constructor
  · rintro ⟨base,S,O,U,p,k,f,av,first,start,other,allow,fix,send,hp,sm,lg,rfl,rfl⟩
    let g : Word A := ⟨k,f,allow⟩
    refine ⟨S,O,U,p,g,⟨base,av,first,start,other,?_,(sends_code A g).mp send,hp,
      sm,lg,.nil start.target⟩,rfl,rfl⟩
    intro z hz
    have eq := fix z z.property (fun h => hz ((A.t.rep.le (point A.t S 0) z).mp h))
    change level A.w (zget (code A.w g.length g.code) z) z at eq
    rw [eval_action g z] at eq
    exact (A.t.rep.tied (g.fn z) z).mp eq
  rintro ⟨S,O,U,p,g,L,rfl,rfl⟩
  exact ⟨L.base,S,O,U,p,g.length,g.code,L.av,L.first,L.start,L.other,g.allowed,
    fixes_of g L.fixed,(sends_code A g).mpr L.sends,L.valid,L.small,L.large,rfl,rfl⟩

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
