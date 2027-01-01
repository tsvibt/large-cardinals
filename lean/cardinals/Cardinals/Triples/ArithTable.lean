module

public import Cardinals.Triples.ArithFixed

/-!
# The two signs of a binary arithmetic formula on numerical arguments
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
namespace ArithmeticRecord
open Records OnePair
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}

structure Trial (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  w : V
  t : Valid false (graph w) (unit w) (carrier w)
  B : V
  H : V
  hb : (point t B H).val = base w
  h : V
  high : 5+1 ≤ h
  rel : V → V → Prop
  ar : ℒₒᵣ-relation rel

namespace Trial
variable (D : Trial V)

abbrev pool := Plan.pool D.t 5 D.B D.H D.hb (plain V) D.h
abbrev L := Cell.domainAt D.t 5 D.B D.H D.hb (plain V) D.h
abbrev K := Cell.pairs D.t 5 D.B D.H D.hb (plain V) D.h
abbrev E := Cell.guard D.t 5 D.B D.H D.hb (plain V) D.h
abbrev signs := Cell.arithmeticSigns D.t 5 D.B D.H D.hb (plain V) D.h D.rel D.ar
abbrev rows := Row.reads D.t D.B D.H D.hb (Cell.policy D.t 5 D.B D.H D.hb (plain V) D.h)

def truth := Cell.arithmetic D.w D.rel
theorem truth_def : ℒₒᵣ-predicate D.truth := Cell.arithmetic_def D.rel D.ar

def side (i z : V) := (i = 2 ∧ D.truth z) ∨ (i = 3 ∧ ¬D.truth z)

theorem side_def : ℒₒᵣ-relation D.side := by
  have := D.truth_def
  unfold side
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := Eq) <;> infer_instance
    apply DefinablePred.comp (P := D.truth); infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq) <;> infer_instance
  apply Definable.not
  apply DefinablePred.comp (P := D.truth); infer_instance

def lower (p z : V) :=
  ¬(leq D.w (π₁ p) (π₁ (π₁ z)) ∨ leq D.w (π₁ p) (π₁ (π₂ z)))

theorem lower_def : ℒₒᵣ-relation D.lower := by
  unfold lower
  apply Definable.not
  apply Definable.or
  · apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableRel₃.comp (P := leq)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def entry (x p j : V) :=
  j = ⟪(4 : V),π₁ p⟫ ∨ j = ⟪(5 : V),atPos D.t p 0⟫ ∨ j = ⟪(6 : V),π₂ p⟫ ∨
  ∃ i r s z, j = ⟪i,r,s,z⟫ ∧ r ∈ carrier D.w ∧ s ∈ carrier D.w ∧
    D.K.valid x z ∧ D.lower p z ∧ D.side i z

theorem entry_def : ℒₒᵣ-relation₃ D.entry := by
  have := D.lower_def
  have := D.side_def
  have := D.K.defined
  unfold entry
  apply Definable.or
  · apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.or
  · apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := atPos D.t) <;> infer_instance
  apply Definable.or
  · apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  iterate 4 apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := D.K.valid) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := D.lower) <;> infer_instance
  apply DefinableRel.comp (P := D.side) <;> infer_instance

end Trial

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
