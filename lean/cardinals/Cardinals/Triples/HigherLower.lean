module

public import Cardinals.Triples.HigherInitial
public import Cardinals.Triples.AmbientLower
public import Cardinals.Triples.HeightReflection

/-! PA reflection for rank segments with higher-order Collection and reflection down to smaller segments. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

namespace Higher
open CodedPair

def schemes : List Query → SetTheorySemisentence 1
  | [] => ⊤
  | q :: qs => collects q.form ⋏ schemes qs

def base (ps : List SetTheorySentence) (ts : List Test) (qs : List Query) :
    SetTheorySemisentence 1 :=
  Height.rankWitness ps ts ⋏ schemes qs

def clubs (qs : List Query) (P : SetTheorySemisentence 1) :
    List Query → SetTheorySemisentence 1
  | [] => ⊤
  | q :: rs => meets qs P q ⋏ clubs qs P rs

/-- One fixed finite list of queries is used at every depth. -/
def tower (ps : List SetTheorySentence) (ts : List Test) (qs : List Query) :
    ℕ → SetTheorySemisentence 1
  | 0 => base ps ts qs
  | n+1 => base ps ts qs ⋏ (returns qs (tower ps ts qs n) ⋏ clubs qs (tower ps ts qs n) qs)

def assertion (ps : List SetTheorySentence) (ts : List Test) (qs : List Query) (n : ℕ) :
    SetTheorySentence := ∀¹ (finds (tower ps ts qs n))

@[simp] theorem schemes_iff {W : Type} [SetStructure W] (qs : List Query) (w : W) :
    (W ⊧/![w] (schemes qs)) ↔ ∀ q ∈ qs, Collection w q.form := by
  induction qs with
  | nil => simp [schemes]
  | cons q qs ih => simp [schemes,ih]

variable {U W V : Type} [SetStructure U] [SetStructure W] [SetStructure V]
  [Nonempty U] [Nonempty W] [Nonempty V]
  [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → V} {w : W} {D : V} (a : AmbientPair j i w D)

omit [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
include a in
theorem clubs_at (qs : List Query) (P : SetTheorySemisentence 1) (hit : W ⊧/![w] P)
    (rs : List Query) : W ⊧/![w] (clubs qs P rs) := by
  have : W↓[ℒₛₑₜ] ⊧* 𝗭 := Semantics.ModelsSet.of_subset
    (inferInstance : W↓[ℒₛₑₜ] ⊧* 𝗭𝗙) Set.subset_union_left
  induction rs with
  | nil => simp [clubs]
  | cons q rs ih => exact ⟨meet_step a qs P hit q,ih⟩

include a in
theorem tower_at (ps : List SetTheorySentence) (ts : List Test) (qs : List Query)
    (previous : ∀ σ ∈ ps, AmbientConsequence σ) (n : ℕ) : W ⊧/![w] (tower ps ts qs n) := by
  have := (show W↓[ℒₛₑₜ] ⊧* 𝗭 from Semantics.ModelsSet.of_subset
    (inferInstance : W↓[ℒₛₑₜ] ⊧* 𝗭𝗙) Set.subset_union_left)
  have frag : W ⊧/![w] (fragment ps) := by
    induction ps with
    | nil => simp [fragment]
    | cons σ ps ih =>
      have yes := previous σ (by simp) U W V j i w D a
      have eq : (U↓[ℒₛₑₜ] ⊧ σ) ↔ (W↓[ℒₛₑₜ] ⊧ σ) := by
        simpa [Matrix.empty_eq] using a.pair.elementary σ ![]
      have names : Names j w ![] ![w] := ⟨fun z => Fin.elim0 z,rfl⟩
      exact ⟨(a.pair.within_iff σ names).mp (eq.mpr yes),
        ih fun t h => previous t (List.mem_cons_of_mem _ h)⟩
  have first : W ⊧/![w] (base ps ts qs) :=
    ⟨⟨Height.level_at a.pair,a.pair.closed_at,frag,a.pair.reflects_at ts⟩,
      (schemes_iff qs w).mpr fun q _ => collect_inside a q.2 q.1⟩
  induction n with
  | zero => exact first
  | succ n ih => exact ⟨first,return_step a qs _ ih,clubs_at a qs _ ih qs⟩

theorem consequence (ps : List SetTheorySentence) (ts : List Test) (qs : List Query)
    (previous : ∀ σ ∈ ps, AmbientConsequence σ) (n : ℕ) :
    AmbientConsequence (assertion ps ts qs n) := by
  intro U W V _ _ _ _ _ _ _ _ _ j i w D a
  have eq : (U↓[ℒₛₑₜ] ⊧ assertion ps ts qs n) ↔ (W↓[ℒₛₑₜ] ⊧ assertion ps ts qs n) := by
    simpa [Matrix.empty_eq] using a.pair.elementary (assertion ps ts qs n) ![]
  exact eq.mp fun x => a.pair.finds_at _ (tower_at a ps ts qs previous n) x

end Higher

open Higher

/-- The lists and depth are arbitrary standard inputs. The PA theorem
covers all proof codes of this fixed extension, including nonstandard ones. -/
theorem f_implies_higher_reflection (ps : List SetTheorySentence) (ts : List CodedPair.Test)
    (qs : List Query) (n : ℕ) (baseZF : ∀ σ ∈ ps, σ ∈ 𝗭𝗙) :
    𝗣𝗔 ⊢ F 🡒 extensionReflection {Higher.assertion ps ts qs n} := by
  apply f_implies_ambient_reflection
  intro σ h
  rw [Finset.mem_singleton.mp h]
  apply Higher.consequence
  intro φ mem _ _ _ _ _ _ _ _ _ _ z _ _ _ _ _ _
  exact models_theory_iff.mp z φ (baseZF φ mem)

theorem higher_reflection_of_triples (ps : List SetTheorySentence) (ts : List CodedPair.Test)
    (qs : List Query) (n : ℕ) (baseZF : ∀ σ ∈ ps, σ ∈ 𝗭𝗙)
    (f : ∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p) :
    ArithmeticReflection (extendZF {Higher.assertion ps ts qs n}) :=
  (extensionReflection_iff _).mp ((Semantics.Imp.models_imply.mp
    (models_of_provable (M := ℕ) inferInstance (f_implies_higher_reflection ps ts qs n baseZF)))
    (F_iff.mpr f))

end Cardinals.Triples
end
