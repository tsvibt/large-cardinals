module

public import Cardinals.Triples.SepForm

/-!
# Bounded satisfaction over well-founded names in the set language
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

namespace Profile.Matrix



/-- H takes a formula, a bound arity and a combined assignment.
The default domain uses every good name. A smaller domain can keep
the very same readings of the atoms. -/
structure Truth (N : V) (E : V → V → Prop) (H : V → V → V → Prop)
    (Dom : V → Prop := Good E) : Prop where
  defined : ℒₒᵣ-relation₃ H
  rel : ∀ k r n v I, (ℒₛₑₜ).IsRel k r → IsSemitermVec ℒₛₑₜ k n v → qqRel k r v+n ≤ N →
    (H (qqRel k r v) n I ↔ Interpreted E r (addrVal n I v.[0]) (addrVal n I v.[1]))
  nrel : ∀ k r n v I, (ℒₛₑₜ).IsRel k r → IsSemitermVec ℒₛₑₜ k n v → qqNRel k r v+n ≤ N →
    (H (qqNRel k r v) n I ↔ ¬Interpreted E r (addrVal n I v.[0]) (addrVal n I v.[1]))
  top : ∀ n I, qqVerum+n ≤ N → H qqVerum n I
  bot : ∀ n I, qqFalsum+n ≤ N → ¬H qqFalsum n I
  conj : ∀ u v n I, qqAnd u v+n ≤ N → IsSemiformula ℒₛₑₜ n u → IsSemiformula ℒₛₑₜ n v →
    (H (qqAnd u v) n I ↔ H u n I ∧ H v n I)
  disj : ∀ u v n I, qqOr u v+n ≤ N → IsSemiformula ℒₛₑₜ n u → IsSemiformula ℒₛₑₜ n v →
    (H (qqOr u v) n I ↔ H u n I ∨ H v n I)
  all : ∀ u n I, qqAll u+n ≤ N → IsSemiformula ℒₛₑₜ (n+1) u →
    (H (qqAll u) n I ↔ ∀ x, Dom x → H u (n+1) (prepend x I))
  exs : ∀ u n I, qqExs u+n ≤ N → IsSemiformula ℒₛₑₜ (n+1) u →
    (H (qqExs u) n I ↔ ∃ x, Dom x ∧ H u (n+1) (prepend x I))

def evalAt (T : V) (P : V → Prop) (c n I : V) := P ⟪lookup T c n,n,I⟫

theorem eval_def {P : V → Prop} (T : V) (dp : ℒₒᵣ-predicate P) : ℒₒᵣ-relation₃ (evalAt T P) := by
  unfold evalAt
  definability

theorem bound_lookup (T : V) (h : c+n ≤ N) : lookup T c n+n ≤ T+N :=
  add_le_add ((get_le (zget T c) n).trans (get_le T c)) (le_add_self.trans h)

open TemplateOps
namespace Templates

variable (K : Templates V) {P : V → Prop}

theorem read_all (sat : Compositional B P) (sf : IsSemiformula ℒₛₑₜ (n+1) u)
    (bd : K.guardAll n u+n ≤ B) (I : V) :
    P ⟪K.guardAll n u,n,I⟫ ↔ ∀ x, Good (interp P 1) x → P ⟪u,n+1,prepend x I⟫ := by
  have g := (K.rg (n+1)).negative
  have body := IsSemiformula.or.mpr ⟨g.1,sf⟩
  have h : qqOr (deny (K.good (n+1))) u+(n+1) ≤ B := bindBudget bd (by simp [guardAll])
  refine (sat.quantifiers.all _ _ _ bd body).trans (forall_congr' fun x => ?_)
  simp only [sat.booleans.disj _ _ _ _ h g.1 sf,g.2 B P sat (subBudget h (by simp)),hd_addr]
  tauto

theorem read_ex (sat : Compositional B P) (sf : IsSemiformula ℒₛₑₜ (n+1) u)
    (bd : K.guardEx n u+n ≤ B) (I : V) :
    P ⟪K.guardEx n u,n,I⟫ ↔ ∃ x, Good (interp P 1) x ∧ P ⟪u,n+1,prepend x I⟫ := by
  have g := K.rg (n+1)
  have body := IsSemiformula.and.mpr ⟨g.1,sf⟩
  have h : qqAnd (K.good (n+1)) u+(n+1) ≤ B := bindBudget bd (by simp [guardEx])
  refine (sat.quantifiers.exs _ _ _ bd body).trans (exists_congr fun x => ?_)
  simp only [sat.booleans.conj _ _ _ _ h g.1 sf,g.2 B P sat (subBudget h (by simp)),hd_addr]

end Templates

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
