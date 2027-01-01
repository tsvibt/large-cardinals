module

public import Cardinals.Triples.CutTruthSuccessor

/-!
# Selected equality and least named representatives
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.CutTruth
open Language IsMapping Code Code.Internal Bounded.Store.GroundCode

set_option maxHeartbeats 3500000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w a b x y i j k n r h l z p q e u v S T U W X Y Z : M}

/-- A relation symbol for numerical equality can identify different names. -/
structure Congruent (I : Interpretation M) (r : M) : Prop where
  refl : ∀ x, I.rel r x x
  subst : ∀ {x y z u}, I.rel r x y → I.rel r z u → ∀ i, I.rel i x z → I.rel i y u

theorem Book.congruent (B : Book M) (g s : M) (R : M → M → M → Prop)
    (eq : ∀ x y, R r x y ↔ x = y) : Congruent (B.interpret g s R) r := by
  constructor
  · intro x
    exact ⟨∅,by simp,0,0,fun _ _ _ => (eq _ _).mpr rfl⟩
  intro x y z u xy zu i xz
  refine Plan.Supports.imp (Plan.Supports.and (Plan.Supports.and xy zu) xz) ?_
  rintro v ⟨⟨h,k⟩,p⟩
  rw [(eq _ _).mp h,(eq _ _).mp k] at p
  exact p

namespace Interpretation

variable (I : Interpretation M) (r : M)

def reduced : Interpretation M where
  named x := I.named x ∧ ∀ y < x, I.named y → ¬ I.rel r x y
  rel := I.rel

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem reduced_def (d : ℒₒᵣ-predicate I.named) (a : ℒₒᵣ-relation₃ I.rel) :
    ℒₒᵣ-predicate (I.reduced r).named := by
  change ℒₒᵣ-predicate[M] (fun x => I.named x ∧ ∀ y < x, I.named y → ¬ I.rel r x y)
  apply Definable.and
  · exact d
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.imp
  · apply DefinablePred.comp (P := I.named); infer_instance
  apply Definable.not
  apply DefinableRel₃.comp (P := I.rel) <;> infer_instance

end Interpretation

namespace Congruent

variable {I : Interpretation M}
omit [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem symm (c : Congruent I r) (h : I.rel r x y) : I.rel r y x :=
  c.subst h (c.refl x) r (c.refl x)

theorem represent (c : Congruent I r) (d : ℒₒᵣ-predicate I.named)
    (a : ℒₒᵣ-relation₃ I.rel) (hx : I.named x) :
    ∃ y, (I.reduced r).named y ∧ I.rel r x y := by
  have ar : ℒₒᵣ-predicate[M] (fun y => I.named y ∧ I.rel r x y) := by
    apply Definable.and
    · exact d
    apply DefinableRel₃.comp (P := I.rel) <;> infer_instance
  obtain ⟨y,⟨hy,h⟩,prior⟩ := least_arith ar ⟨x,hx,c.refl x⟩
  refine ⟨y,⟨hy,?_⟩,h⟩
  intro z zy hz yz
  exact prior z zy ⟨hz,c.subst (c.refl x) yz r h⟩

theorem equality (c : Congruent I r) (hx : (I.reduced r).named x)
    (hy : (I.reduced r).named y) : (I.reduced r).rel r x y ↔ x = y := by
  refine ⟨fun h => ?_,by rintro rfl; exact c.refl x⟩
  rcases lt_trichotomy x y with lt | eq | gt
  · exact (hy.2 x lt hx.1 (c.symm h)).elim
  · exact eq
  exact (hx.2 y gt hy.1 h).elim

end Congruent

end Cardinals.Triples.Selection.CutTruth
end
