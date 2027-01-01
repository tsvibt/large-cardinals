module

public import Cardinals.Triples.ExtensionWitness

/-!
# Iterating the finite reflection requirement

Each step requires a single transitive, subset-closed set above any
parameter. Its induced membership structure satisfies the preceding
step, the fixed fragment, and reflects the fixed formulas. The iteration
index is external and finite.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples
open CodedPair

theorem PairConsequence.inside {U W : Type} [SetStructure U] [SetStructure W]
    [Nonempty U] [Nonempty W] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {j : U → W} {w : W} (a : CodedPair j w) {σ : SetTheorySentence} (h : PairConsequence σ) :
    W ⊧/![w] (within σ) := by
  have eq : (U↓[ℒₛₑₜ] ⊧ σ) ↔ (W↓[ℒₛₑₜ] ⊧ σ) := by
    simpa [Matrix.empty_eq] using a.elementary σ ![]
  have names : Names j w ![] ![w] := ⟨fun i => Fin.elim0 i,rfl⟩
  exact (a.within_iff σ names).mp (eq.mpr (h U W j w a))

/-- Closure under a finite list of previous consequences, all
realized in the same set. -/
theorem reflectingSet_of_pair (ps : List SetTheorySentence) (ts : List Test)
    (previous : ∀ σ ∈ ps, PairConsequence σ) : PairConsequence (reflectingSet ps ts) := by
  intro U W _ _ _ _ _ _ j w a
  have fragments : W ⊧/![w] (fragment ps) := by
    induction ps with
    | nil => simp [fragment]
    | cons p ps ih =>
      exact ⟨(previous p (by simp)).inside a,ih fun σ h => previous σ (List.mem_cons_of_mem _ h)⟩
  have h : W ⊧/![w] (witness ps ts) := ⟨a.closed_at,fragments,a.reflects_at ts⟩
  have eq : (U↓[ℒₛₑₜ] ⊧ reflectingSet ps ts) ↔ (W↓[ℒₛₑₜ] ⊧ reflectingSet ps ts) := by
    simpa [Matrix.empty_eq] using a.elementary (reflectingSet ps ts) ![]
  exact eq.mp fun x => a.finds_at _ h x

def reflectingTower (ps : List SetTheorySentence) (ts : List Test) : ℕ → SetTheorySentence
  | 0 => reflectingSet ps ts
  | n+1 => reflectingSet (reflectingTower ps ts n :: ps) ts

theorem reflectingTower_pair (ps : List SetTheorySentence) (ts : List Test)
    (base : ∀ σ ∈ ps, σ ∈ 𝗭𝗙) (n : ℕ) : PairConsequence (reflectingTower ps ts n) := by
  induction n with
  | zero => exact reflectingSet_pair ps ts base
  | succ n ih =>
    apply reflectingSet_of_pair
    intro σ h
    rcases List.mem_cons.mp h with rfl | mem
    · exact ih
    intro _ _ _ _ _ _ _ hW _ _ _
    exact models_theory_iff.mp hW _ (base σ mem)

theorem f_implies_tower_reflection (ps : List SetTheorySentence) (ts : List Test)
    (base : ∀ σ ∈ ps, σ ∈ 𝗭𝗙) (n : ℕ) :
    𝗣𝗔 ⊢ F 🡒 extensionReflection {reflectingTower ps ts n} := by
  refine f_implies_extension_reflection _ ?_
  intro σ h
  rw [Finset.mem_singleton.mp h]
  exact reflectingTower_pair ps ts base n

end Cardinals.Triples
end
