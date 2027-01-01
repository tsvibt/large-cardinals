module

public import Cardinals.Triples.HeightLower
public import Cardinals.Triples.ExtensionTower

/-!
# Arithmetic reflection with a finite list of correctness requirements on rank levels
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples
open CodedPair

set_option maxHeartbeats 2500000

namespace Height

/-- The height is an uncountable cardinal and a limit ordinal, hence
an initial ordinal above ω with no largest element. For any X in the
level the two size tests are taken in the ambient membership model. -/
def rankLevel : SetTheorySemisentence 1 :=
  f“w. ∃ k, !Huge.UncountableCardinal.dfn k ∧ !Positive.limitDef k ∧
    (∀ x, x ∈ w ↔ ∃ a ∈ k, ∃ y, !stageDef y a ∧ x ∈ y) ∧
    (∀ X ∈ w, ¬ !CardLE.dfn k X ∧ ∀ g ∈ !function.dfn k X, !range.dfn g ≠ k)”

theorem level_at {U W : Type} [SetStructure U] [SetStructure W]
    [Nonempty U] [Nonempty W] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {j : U → W} {w : W} (a : CodedPair j w) : W ⊧/![w] rankLevel := by
  obtain ⟨κ,h⟩ := exists_cut a.elementary a.transitive a.subsets w a.code
  have lev : ∀ x : W, x ∈ w ↔ ∃ b ∈ κ, ∃ y, (W ⊧/![y,b] stageDef) ∧ x ∈ y := by
    intro x
    rw [← h.level_eq a.code,mem_level]
    refine exists_congr fun b => and_congr_right fun hb => ?_
    have o := ((h.ordinals _).mp hb).1
    simp only [eval_stageDef o,exists_eq_left]
  have sz : ∀ X ∈ w, ¬CardLE κ X ∧ ∀ g ∈ κ ^ X, range g ≠ κ := by
    rw [← h.level_eq a.code]
    exact fun _ hx => ⟨h.level_no_injection hx,h.level_no_surjection hx⟩
  unfold rankLevel
  simp
  exact ⟨κ,h.uncountable,h.limit,lev,sz⟩

def rankWitness (ps : List SetTheorySentence) (ts : List Test) : SetTheorySemisentence 1 :=
  rankLevel ⋏ witness ps ts

def rankReflection (ps : List SetTheorySentence) (ts : List Test) : SetTheorySentence :=
  ∀¹ (finds (rankWitness ps ts))

theorem rankReflection_pair (ps : List SetTheorySentence) (ts : List Test)
    (previous : ∀ σ ∈ ps, PairConsequence σ) : PairConsequence (rankReflection ps ts) := by
  intro U W _ _ _ _ _ _ j w a
  have fragments : W ⊧/![w] (fragment ps) := by
    induction ps with
    | nil => simp [fragment]
    | cons p ps ih =>
      exact ⟨(previous p (by simp)).inside a,ih fun σ h => previous σ (List.mem_cons_of_mem _ h)⟩
  have h : W ⊧/![w] (rankWitness ps ts) :=
    ⟨level_at a,a.closed_at,fragments,a.reflects_at ts⟩
  have eq : (U↓[ℒₛₑₜ] ⊧ rankReflection ps ts) ↔ (W↓[ℒₛₑₜ] ⊧ rankReflection ps ts) := by
    simpa [Matrix.empty_eq] using a.elementary (rankReflection ps ts) ![]
  exact eq.mp fun x => a.finds_at _ h x

def rankTower (ps : List SetTheorySentence) (ts : List Test) : ℕ → SetTheorySentence
  | 0 => rankReflection ps ts
  | n+1 => rankReflection (rankTower ps ts n :: ps) ts

theorem rankTower_pair (ps : List SetTheorySentence) (ts : List Test)
    (base : ∀ σ ∈ ps, σ ∈ 𝗭𝗙) (n : ℕ) : PairConsequence (rankTower ps ts n) := by
  have lift (σ) (mem : σ ∈ ps) : PairConsequence σ :=
    fun _ _ _ _ _ _ _ hW _ _ _ => models_theory_iff.mp hW _ (base σ mem)
  induction n with
  | zero => exact rankReflection_pair ps ts lift
  | succ n ih =>
    apply rankReflection_pair
    intro σ h
    rcases List.mem_cons.mp h with rfl | mem
    · exact ih
    exact lift σ mem

end Height

/-- The correctness list, fragment and iteration count are fixed externally.
Arbitrary internal proofs in the resulting finite extension are covered. -/
theorem f_implies_rank_tower_reflection (ps : List SetTheorySentence) (ts : List Test)
    (base : ∀ σ ∈ ps, σ ∈ 𝗭𝗙) (n : ℕ) :
    𝗣𝗔 ⊢ F 🡒 extensionReflection {Height.rankTower ps ts n} := by
  refine f_implies_extension_reflection _ ?_
  intro σ h
  rw [Finset.mem_singleton.mp h]
  exact Height.rankTower_pair ps ts base n

end Cardinals.Triples
end
