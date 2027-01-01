module

public import Cardinals.Triples.Reduction

/-! A single bounded matrix for each problem, with the witness bound in slot zero.
All evaluations below apply to arbitrary models of PA. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code
open IsMapping
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem primitive (q : Bool) : PrimrecRel (Check q : ℕ → ℕ → Prop) := by
  have h := delta0_primrec Empty.elim (checkDef q).sigmaZero
  let a : ℕ × ℕ → List.Vector ℕ 2 := fun p => p.2 ::ᵥ p.1 ::ᵥ List.Vector.nil
  have ha : Primrec a := by unfold a; primrec
  apply PrimrecRel.mk
  apply (h.comp ha).of_eq
  intro p
  simp [a, List.Vector.cons_get]

def problem (q : Bool) : Problem := ⟨Check q, primitive q⟩

def presentation (q : Bool) : Presentation (problem q) where
  matrix := (checkDef q).val
  bounded := (checkDef q).sigmaZero.of_zero
  correct n := by simp [problem]

theorem sentence_iff (q : Bool) :
    (V↓[ℒₒᵣ] ⊧ (presentation q).sentence) ↔ ∀ n : V, ∃ w, Check q n w := by
  simp [Presentation.sentence, presentation]

end Cardinals.Triples.Code

namespace Cardinals.Triples

def F := (Code.presentation false).sentence
def Q := (Code.presentation true).sentence

theorem q_implies_f_isigma1 : 𝗜𝚺₁ ⊢ Q 🡒 F := by
  apply Arithmetic.complete.{0}
  intro M _ _
  apply Semantics.Imp.models_imply.mpr
  rw [Q, F, Code.sentence_iff, Code.sentence_iff]
  exact fun h n => Code.cut n (h _)

theorem q_implies_f : 𝗣𝗔 ⊢ Q 🡒 F :=
  Entailment.WeakerThan.pbl (𝓢 := 𝗜𝚺₁) q_implies_f_isigma1

open FFL.FirstOrder.SetTheory in
/-- U4 also converts a set-theoretic proof of Q without a soundness assumption. -/
theorem upper_of_q {S : SetTheory} (base : 𝗭𝗙𝗖 ⊆ S)
    (q : Upper (Code.presentation true) S) :
    Upper (Code.presentation false) S :=
  q.reduce base q_implies_f

end Cardinals.Triples
end
