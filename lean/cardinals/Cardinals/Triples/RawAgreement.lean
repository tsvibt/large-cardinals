module

public import Cardinals.Triples.RawTests

/-!
# Agreement with the typed command semantics
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

variable (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))
  (hb : (point t (start o) (ht o)).val = base (worldOf o))

include t in
theorem observed_eq (i S a : V) : observed o i S a ↔ LabelsPA.Filter.observes t i S a := by
  simp only [observed, GroundCode.entry_eq t]
  rfl

include t hb in
theorem guard_iff (d : LabelsPA.Filter V) (S a : V) :
    guarded o S a ↔ Cell.full t 5 (start o) (ht o) hb d S a := by
  rw [guarded,GroundCode.position_iff t]
  apply and_congr _ Iff.rfl
  unfold low
  apply and_congr _ Iff.rfl
  apply not_congr
  simp only [send,GroundCode.entry_eq t,GroundCode.column_iff t]
  constructor
  · rintro ⟨f,hf,U,col,moved,hit⟩
    obtain ⟨F,rfl⟩ := (action_iff (t := t) hb).mp hf
    exact ⟨F,U,0,col,(fits_iff t F _ _ _).mp moved,hit⟩
  rintro ⟨F,U,_,col,moved,hit⟩
  exact ⟨_,(action_iff (t := t) hb).mpr ⟨F,rfl⟩,U,col,(fits_iff t F _ _ _).mpr moved,hit⟩

include t hb in
theorem reject_iff (d : LabelsPA.Filter V) (i S a : V) (sign : i = 2 ∨ i = 3) :
    reject o i S a ↔
      ((Ground.policy t (ht o) (start o) d).restricted.ordered.reading t hb sign).K.holds S a := by
  unfold reject
  apply not_congr
  simp only [triple,send,GroundCode.entry_eq t,GroundCode.column_iff t,observed_eq t]
  constructor
  · rintro ⟨f,hf,U,col,moved,hit⟩
    obtain ⟨F,rfl⟩ := (action_iff (t := t) hb).mp hf
    exact ⟨F,U,0,col,(fits_iff t F _ _ _).mp moved,hit⟩
  rintro ⟨F,U,_,col,moved,hit⟩
  exact ⟨_,(action_iff (t := t) hb).mpr ⟨F,rfl⟩,U,col,(fits_iff t F _ _ _).mpr moved,hit⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
