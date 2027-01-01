module

public import Cardinals.Triples.RawTransport
public import Cardinals.Triples.RawAtoms

/-!
# The numerical law agrees with the retained record semantics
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

set_option maxHeartbeats 550000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

variable (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
variable (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))
  (hb : (point t (start o) (ht o)).val = base (worldOf o))
variable (hi : 5+1 ≤ ht o)
local notation "M" => trial R ar t hb hi

theorem eligible_iff (T a : V) : eligible o T a ↔ usable M T a := by
  simp only [eligible,member_iff t hb,guard_iff t hb (plain V),GroundCode.entry_eq t]
  rfl

theorem reading_iff (b c n T W q a : V) :
    reading o b ⟪c,n⟫ ⟪T,W⟫ ⟪q,a⟫ ↔ RecordsBits M b c n T W q a := by
  let d := Cell.policy t 5 (start o) (ht o) hb (plain V) (ht o)
  have no := reject_iff t hb d 2
  simp only [reading,pi₁_pair,pi₂_pair,pass,afterPair,send,flagAt,member_iff t hb,
    guard_iff t hb (plain V),no _ _ (.inl rfl),observed_eq t,GroundCode.entry_eq t]
  rfl

theorem persists_iff (b c n T q a : V) :
    persists o b ⟪c,n⟫ T ⟪q,a⟫ ↔ TrialOrder.Stable M b c n T q a := by
  simp only [persists,GroundCode.chain_iff t,reading_iff R ar t hb hi]
  rfl

theorem image_iff (D n k f T W q v : V) :
    tupleImage o (width D n) ⟪code (worldOf o) k f,T,W⟫ q v ↔
      v = transferTuple M D n T W k f q := by
  simp only [tupleImage,pi₁_pair,pi₂_pair,send,GroundCode.entry_eq t]
  constructor
  · intro h
    apply Tuples.Maps.eq
    refine ⟨h.1,?_⟩
    intro i hi
    rw [actOne_eq]
    exact h.2 i hi
  rintro rfl
  exact ⟨(moved_maps _ _ _ _).1,
    fun i hidx => moved_item (trial R ar t hb hi).L _ k f (coord t T 0) (coord t W 0) q hidx⟩

theorem durable_iff (D b c n T q a : V) :
    durableTest D o b ⟪c,n⟫ T ⟪q,a⟫ ↔ Durable M D b c n T q a := by
  simp only [durableTest,pi₁_pair,pi₂_pair,GroundCode.column_iff t,
    image_iff R ar t hb hi,persists_iff R ar t hb hi,permitted,lands,send,GroundCode.entry_eq t]
  constructor
  · intro keep W col k f ok land
    exact keep W col k f ok land _ rfl
  intro keep W col k f ok land v eq
  subst v
  exact keep W col k f ok land

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
