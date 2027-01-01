module

public import Cardinals.Triples.ClauseSeparation

/-!
# One satisfaction predicate for an arbitrary internal history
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

theorem traces_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m : V) (H₀ : V → V) (req : ∀ d, RequestsAt N s m d (H₀ d)) :
    ∃ D, ∃ P : V → Prop, Enough D (withProbes N) ∧ Compositional (withProbes N) P ∧
      Numerals P R s ∧ Traces P s m D (H₀ D) := by
  have req' : ∀ d, RequestsAt (withProbes N) s m d (H₀ d) := by
    intro d i hi
    obtain ⟨⟨bd,sf⟩,refs⟩ := req d i hi
    exact ⟨⟨bd.trans le_self_add,sf⟩,refs⟩
  obtain ⟨D,size⟩ := enough (withProbes N)
  obtain ⟨P,real,sat⟩ := separated_truth R ar _ D s m H₀ req' model size (probes_fit N)
  exact ⟨D,P,size,sat,real.forget_cuts.numerals (probes_fit N),real.traces (probes_fit N)⟩

def budget (N H : V) := N+(H+(H+1+1))

theorem budget_bound (N H i : V) : formulaOf H i+(depthOf H i+1+1) ≤ budget N H := by
  have c : formulaOf H i ≤ H := (pi₁_le_self _).trans (get_le H i)
  have n : depthOf H i ≤ H :=
    (pi₁_le_self _).trans ((pi₂_le_self _).trans (get_le H i))
  exact (add_le_add c (add_le_add (add_le_add n le_rfl) le_rfl)).trans le_add_self

def Script (s m H : V) :=
  ∀ i < m, IsSemiformula ℒₛₑₜ (depthOf H i+1+1) (formulaOf H i) ∧
    ∀ k, validRef s i (refAt H i k)

theorem script_fits (script : Script s m H) (N D : V) : RequestsAt (budget N H) s m D H :=
  fun i hi => ⟨⟨budget_bound _ _ _,(script i hi).1⟩,fun k _ => (script i hi).2 k⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
