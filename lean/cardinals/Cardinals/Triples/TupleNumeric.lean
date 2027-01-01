module

public import Cardinals.Triples.TupleGround

/-!
# Signed atomic relations on bottom labels

For equality and numerical membership the primitive checks now
follow from the actual label fields. This gives an end-to-end case
of compilation with no primitive-table or sign hypotheses.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open Signs
namespace Numeric
variable {w : V} (t : Valid false (graph w) (unit w) (carrier w))
    (B H : V) (hb : (point t B H).val = base w) (d : LabelsPA.Filter V)
    {x a n h S : V}

def relation (R : V → V → Prop) (ar : ℒₒᵣ-relation R) :
    RankTest ((baseSlots t B H hb d).prod (baseSlots t B H hb d)) (1+1) where
  holds _ a := R (LabelsPA.fieldAt (π₁ a) 5) (LabelsPA.fieldAt (π₂ a) 5)
  defined := by
    apply DefinableRel.comp (P := R)
    · apply DefinableFunction₂.comp (F := LabelsPA.fieldAt)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply DefinableFunction₂.comp (F := LabelsPA.fieldAt)
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  image := by
    intro S U a _ dst ha f eq yes
    have l := value_push t B H hb d f (point t S 0) (point t U 0) ha.1 (eq 0 zero_le).1 dst.start
    have r := value_push t B H hb d f (point t S 0) (point t U 0) ha.2 (eq 0 zero_le).1 dst.start
    simp only [Slots.push,Slots.prod,pi₁_pair,pi₂_pair]
    rw [← l,← r] at yes
    exact yes
  grow := by
    intro S U a _ dst ha rise yes
    let f := Action.unit t (point t B H)
    have xy : t.table.le (f.fn (point t S 0)) (point t U 0) := by
      unfold f
      rw [Action.unit_apply]
      exact rise.mono zero_le
    have l := value_push t B H hb d f (point t S 0) (point t U 0) ha.1 xy dst.start
    have r := value_push t B H hb d f (point t S 0) (point t U 0) ha.2 xy dst.start
    simp only [Slots.extend,Slots.push,Slots.prod,pi₁_pair,pi₂_pair]
    rw [← l,← r] at yes
    exact yes

def polar (R : V → V → Prop) (ar : ℒₒᵣ-relation R) :
    Signs ((baseSlots t B H hb d).prod (baseSlots t B H hb d)) (1+1) :=
  ⟨relation t B H hb d R ar,relation t B H hb d (fun x y => ¬R x y) (Definable.not ar)⟩

theorem safe (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (hi : 1+1 < h) :
    Safe (twoQualified (guard t B H hb d) hi.le) (polar t B H hb d R ar) (0+1) := by
  apply Safe.weaken (mk := (show (0 : V) ≤ 0+1 from zero_le))
  apply Signs.literal hi
  intro _ _ _ _ _
  exact Iff.rfl

def equal := polar t B H hb d Eq (by apply DefinableRel.comp (P := Eq) <;> infer_instance)

def member := polar t B H hb d (· < ·)
  (by apply DefinableRel.comp (P := (· < ·)) <;> infer_instance)

theorem bottom (N : V) (start : Column t H B) :
    ∃ bound, ∀ h : V, bound < h → ∀ hi : 1+1 < h,
      Compiled (guard t B H hb d) hi.le (equal t B H hb d) (member t B H hb d) N := by
  have small : (1 : V)+1 ≤ 1+1+1+1+1+1 :=
    (lt_add_one _).le.trans ((lt_add_one _).le.trans ((lt_add_one _).le.trans (lt_add_one _).le))
  obtain ⟨bound,go⟩ := compile_on (L := baseSlots t B H hb d) N small
  refine ⟨bound,fun h high hi => go h high hi.le _ _ _ start hb (bounded_base t B H hb d) ?_ ?_⟩
  · exact safe t B H hb d Eq (by apply DefinableRel.comp (P := Eq) <;> infer_instance) hi
  exact safe t B H hb d (· < ·)
    (by apply DefinableRel.comp (P := (· < ·)) <;> infer_instance) hi

end Numeric

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
