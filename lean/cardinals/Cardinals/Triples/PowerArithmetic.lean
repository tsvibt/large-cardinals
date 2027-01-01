module

public import Cardinals.Triples.PowerBST

/-!
# Canonical arithmetic names for the basic set model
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


namespace Profile

variable {E : V → V → Prop}

def Canonical (E : V → V → Prop) (x : V) := Good E x ∧ ∀ i < x, ¬Related E x i

theorem good_def (d : ℒₒᵣ-relation E) : ℒₒᵣ-predicate (Good E) := by
  unfold Good
  definability

theorem related_def (d : ℒₒᵣ-relation E) : ℒₒᵣ-relation (Related E) := by
  have agree : ℒₒᵣ-relation₃ (Agree E) := by
    unfold Agree
    definability
  unfold Related Region Stable Match
  definability

theorem member_def (d : ℒₒᵣ-relation E) : ℒₒᵣ-relation (Member E) := by
  have := related_def d
  unfold Member
  definability

theorem canonical_def (d : ℒₒᵣ-relation E) : ℒₒᵣ-predicate (Canonical E) := by
  have := related_def d
  have := good_def d
  unfold Canonical
  definability

namespace World

variable (w : World E)

theorem canonical (d : ℒₒᵣ-relation E) (u : w.Sets) :
    ∃! x, Canonical E x ∧ ∃ hx : Good E x, w.obj x hx = u := by
  obtain ⟨a,ha,rfl⟩ := w.onto u
  have defn : ℒₒᵣ-predicate (Related E a) := by
    have := related_def d
    apply DefinableRel.comp (P := Related E) <;> infer_instance
  obtain ⟨x,hx⟩ := least_arith defn ⟨a,w.refl a⟩
  have gx := w.respects ha hx.1
  refine ⟨x,⟨⟨gx,fun i hi xi => hx.2 i hi (w.trans hx.1 xi)⟩,gx,w.obj_eq.mpr hx.1.symm⟩,?_⟩
  rintro y ⟨cy,gy,eq⟩
  have ya := w.obj_eq.mp eq
  exact Least.unique ⟨ya.symm,fun i hi ai => cy.2 i hi (w.trans ya ai)⟩ hx

def presentation (d : ℒₒᵣ-relation E) : {x // Canonical E x} ≃ w.Sets where
  toFun x := w.obj x.val x.property.1
  invFun u := ⟨(w.canonical d u).exists.choose,(w.canonical d u).exists.choose_spec.1⟩
  left_inv x := Subtype.ext ((w.canonical d _).unique (w.canonical d _).exists.choose_spec
    ⟨x.property,x.property.1,rfl⟩)
  right_inv u := by
    obtain ⟨_,eq⟩ := (w.canonical d u).exists.choose_spec.2
    exact eq

theorem presentation_mem (d : ℒₒᵣ-relation E) (x y : {x // Canonical E x}) :
    w.presentation d x ∈ w.presentation d y ↔ Member E x.val y.val := Iff.rfl

end World
end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
