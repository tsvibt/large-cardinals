module

public import Cardinals.Triples.WireRelation
public import Cardinals.Triples.WireSpacing

/-!
# Set-theoretic definitions for reading pairs and indexing the induction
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

namespace Wire
open FFL.FirstOrder.SetTheory Cardinals.Omega
open scoped Cardinals.Triples.Internal
variable {U : Type*} [SetStructure U] [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭]

def Recorded (X x y z : U) :=
  (⟨plus x 1,z⟩ₖ ∈ X ∧ plus x 1 ∈ z) ∧
  (⟨plus y 1,plus z 1⟩ₖ ∈ X ∧ plus y 1 ∈ plus z 1)

def Index (x y n : U) :=
  (x ∈ y ∧ plus (times y y) x = n) ∨ (x ∉ y ∧ plus (plus (times x x) x) y = n)

def offset (n : U) := plus (plus (plus (plus (plus n n) n) 1) 1) 1

def Row (X n : U) :=
  ∀ x ∈ (ω : U), ∀ y ∈ (ω : U), Index x y n → Recorded X x y (offset n)

theorem recorded_def (X : U) : ℒₛₑₜ-relation₃ (Recorded X) := by
  unfold Recorded
  definability

theorem index_def : ℒₛₑₜ-relation₃[U] Index := by
  unfold Index
  definability

theorem offset_def : ℒₛₑₜ-function₁[U] offset := by
  unfold offset
  definability

theorem row_def (X : U) : ℒₛₑₜ-predicate (Row X) := by
  have := recorded_def X
  have := index_def (U := U)
  have := offset_def (U := U)
  unfold Row
  definability

local notation "Q" => translation.Model U

theorem index_iff (x y n : Q) : Index x.val y.val n.val ↔ ⟪x,y⟫ = n := by
  unfold Index
  by_cases h : x < y
  · rw [pair,ite_eq_left h,Omega.Internal.eq_iff_val,Omega.Internal.val_add,Omega.Internal.val_mul]
    simp only [(Omega.Internal.lt_iff _ _).mp h,true_and,not_true,false_and,or_false]
  rw [pair,ite_eq_right h,Omega.Internal.eq_iff_val,Omega.Internal.val_add,Omega.Internal.val_add,
    Omega.Internal.val_mul]
  simp only [mt (Omega.Internal.lt_iff _ _).mpr h,false_and,not_false_eq_true,true_and,false_or]

theorem offset_eq (n : Q) : offset n.val = (block n).val := by
  simp only [block,offset,Omega.Internal.val_add,Omega.Internal.val_one]

theorem row_iff (X : U) (n : Q) :
    Row X n.val ↔ ∀ x y : Q, ⟪x,y⟫ = n → Recorded X x.val y.val (block n).val := by
  constructor
  · intro h x y e
    rw [← offset_eq]
    exact h _ ((dom_iff _).mp x.dom) _ ((dom_iff _).mp y.dom) ((index_iff x y n).mpr e)
  intro h x hx y hy e
  rw [offset_eq]
  let p : Q := ⟨x,(dom_iff _).mpr hx⟩
  let q : Q := ⟨y,(dom_iff _).mpr hy⟩
  exact h p q ((index_iff p q n).mp e)

end Wire

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
