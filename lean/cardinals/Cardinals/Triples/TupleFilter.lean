module

public import Cardinals.Triples.TupleRows

/-!
# Two arithmetic checks at the time a positive label is admitted

A candidate is tested against earlier labels at the same time.
Readings and their denials use raw fields and jumps. They do not
ask whether the candidate already belongs to the new domain.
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
namespace Row
open Signs
variable {w : V} (t : Valid false (graph w) (unit w) (carrier w)) (B H : V)
    (hb : (point t B H).val = base w) (d : LabelsPA.Filter V)
    (h : V) (Q : V → V → Prop)

def GoodAt (S a : V) :=
  Available t H h B S → Column t h S →
    Q S (π₁ a) → Q S (π₁ (π₂ a)) → Q S (π₂ (π₂ a)) →
      (∀ U, Chain t h (0+1) S U →
        ¬((reads t B H hb d).pos.holds S a ∧ (reads t B H hb d).neg.holds S a)) ∧
      ¬((reads t B H hb d).pos.K.holds S a ∧ (reads t B H hb d).neg.K.holds S a)

theorem independent (d' : LabelsPA.Filter V) (S a : V) :
    GoodAt t B H hb d h Q S a ↔ GoodAt t B H hb d' h Q S a :=
  Iff.rfl

variable (hq : ℒₒᵣ-relation Q)

include hq in
theorem good_def : ℒₒᵣ-relation (GoodAt t B H hb d h Q) := by
  have := (reads t B H hb d).pos.defined
  have := (reads t B H hb d).neg.defined
  have := (reads t B H hb d).pos.K.defined
  have := (reads t B H hb d).neg.K.defined
  unfold GoodAt
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Available t) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := Column t) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := Q)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := Q)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := Q)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel₄.comp (P := Chain t)
      · infer_instance
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      · infer_instance
      infer_instance
    apply Definable.not
    apply Definable.and
    · apply DefinableRel.comp (P := (reads t B H hb d).pos.holds) <;> infer_instance
    apply DefinableRel.comp (P := (reads t B H hb d).neg.holds) <;> infer_instance
  apply Definable.not
  apply Definable.and
  · apply DefinableRel.comp (P := (reads t B H hb d).pos.K.holds) <;> infer_instance
  apply DefinableRel.comp (P := (reads t B H hb d).neg.K.holds) <;> infer_instance

def Check (s x a : V) :=
  ∀ u, ⟪x,u⟫ ∈ s → ∀ v, ⟪x,v⟫ ∈ s → ¬Outside w a ⟪u,v⟫ →
    ∀ S, coord t S 0 = x → GoodAt t B H hb d h Q S ⟪a,u,v⟫

include hq in
theorem check_def : ℒₒᵣ-relation₃ (Check t B H hb d h Q) := by
  have := good_def t B H hb d h Q hq
  unfold Check
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel₃.comp (P := Outside)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    infer_instance
  apply DefinableRel.comp (P := GoodAt t B H hb d h Q)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · infer_instance
  apply DefinableFunction₂.comp (F := pair) <;> infer_instance

def screen (hq : ℒₒᵣ-relation Q) : LabelsPA.Filter V where
  test W s x a := Check t B H hb d h Q s x a ∧ d.test W s x a
  arith := by
    have := check_def t B H hb d h Q hq
    have := d.arith
    apply Definable.and
    · apply DefinableRel₃.comp (P := Check t B H hb d h Q) <;> infer_instance
    apply DefinableRel₄.comp (P := d.test) <;> infer_instance

end Row


end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
