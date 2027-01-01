module

public import Cardinals.Triples.SequenceStrong
public import Cardinals.Triples.ConstructSemantics

/-! Express the inner iteration by a definable relation in the ambient model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open Iteration

set_option maxHeartbeats 2000000

variable {V : Type} [SetStructure V] {C : V → Prop}

/-- The additional assignment is unused in the embedded formula. -/
def StrongInside (C : V → Prop) (d x a : V) : Prop :=
  Sat C (Rewriting.emb strongThroughDef) ![x,a] (fun _ => d)

theorem strongInside_def (defC : ℒₛₑₜ-predicate C) (d : V) :
    ℒₛₑₜ-relation (StrongInside C d) := by
  apply sat_def defC (Rewriting.emb strongThroughDef) (fun x y => ![x,y]) (fun _ => d)
  intro i
  have hi : i = 0 ∨ i = 1 := by decide +revert
  rcases hi with rfl | rfl
  · exact Language.DefinableFunction.projection 0
  exact Language.DefinableFunction.projection 1

theorem strongInside_iff [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭]
    (d x a : World C) :
    StrongInside C d.val x.val a.val ↔ StrongThrough x a := by
  have h := eval_iff_sat (Rewriting.emb strongThroughDef) ![x,a] (fun _ => d)
  have e : (fun i => (![x,a] i).val) = ![x.val,a.val] := by
    funext i
    have hi : i = 0 ∨ i = 1 := by decide +revert
    rcases hi with rfl | rfl <;> rfl
  rw [e,Semiformula.eval_emb] at h
  exact h.symm.trans (strongThrough_iff _ _)

end Cardinals.Triples.Construct
end
