module

public import Cardinals.Triples.StageUnionCodes
public import Cardinals.Triples.StageUnionInternal

/-! An initial segment of internal levels uniform in all ZFC derivations.
The additional hypotheses appear negated in the one-sided end sequent. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.StageUnion
open Reflection Selection
open Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom
open Restriction

set_option maxHeartbeats 3000000
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {k : V}

/-- All codes are internal, including the end sequent and its level bound. -/
def SoundBelow (b : V) : Prop :=
  ∀ x d s : V, DerivationOf 𝗭𝗙𝗖 d s →
    (∀ p ∈ s, p = application assertion x ∨ ∃ i < b, p = neg ℒₛₑₜ (code i)) →
    Holds syntaxTests.partialTrue x

def belowFormula : ArithmeticSemisentence 1 :=
  “b. ∀ x d s, !(derivationOf 𝗭𝗙𝗖).sigma.val d s →
    (∀ p, !bitDef.val p s → !(applicationGraph assertion).val p x ∨
      ∃ i < b, ∃ q, !codeGraph.val q i ∧ !(negGraph ℒₛₑₜ).val p q) →
    !syntaxTests.partialTrue.val x”

instance below_defined : ℒₒᵣ-predicate[V] SoundBelow via belowFormula :=
  ⟨fun _ => by simp [belowFormula, SoundBelow, Holds]⟩

private theorem standard_lt (n : ℕ) {i : V} (hi : i < (n : V)) : ∃ j : ℕ, i = j := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    rw [Nat.cast_succ,lt_succ_iff_le] at hi
    rcases hi.eq_or_lt with e|lt
    · exact ⟨n,e⟩
    exact ih lt

theorem sound_standard (f : V↓[ℒₒᵣ] ⊧ F) (large : Large k) (n : ℕ) :
    SoundBelow (n : V) := by
  intro x d s der ends
  have df : ℒₒᵣ-function₁[V] code :=
    FFL.FirstOrder.Defined.to_definable ⟨code_defined.df⟩
  obtain ⟨t,ht⟩ := finite_range df (n : V)
  obtain ⟨E,valid,read⟩ := stageUnion_evaluation f large (d+t) x
  have lines := E.lines 𝗭𝗙𝗖 (by
    intro a p w h hp _ hw e ok
    exact ⟨p,hp,valid p ((p_lt_axm a p w).trans_le h)
      (.inl (Theory.mem_axiomClass_iff.mpr ⟨w,hw⟩)) e ok⟩)
  have yes := lines d le_self_add der.2
  rw [der.1] at yes
  apply read
  intro e he
  obtain ⟨p,hp,truth⟩ := yes e he
  rcases ends p hp with rfl | ⟨i,hi,rfl⟩
  · exact truth
  have small : code i < d+t := (lt_of_mem ((ht _).mpr ⟨i,hi,rfl⟩)).trans_le le_add_self
  have denied := Evaluation.member_lt_in (D := d+t) 𝗭𝗙𝗖 der le_self_add hp
  obtain ⟨j,rfl⟩ := standard_lt n hi
  rw [code_quote] at small denied truth
  have form : IsFormula ℒₛₑₜ (⌜Construct.stageAssertion j⌝ : V) := by
    exact Sentence.quote_isSemiformula₀ _
  exact ((E.complement e he _ small form denied).mp truth
    (valid _ small (.inr ⟨j,rfl⟩) e he)).elim

/-- One nonstandard bound works simultaneously for every internal proof
and every input. This does not assert that all bounds work. -/
theorem sound_nonstandard (f : V↓[ℒₒᵣ] ⊧ F) (large : Large k) :
    ∃ b : V, Large b ∧ SoundBelow b := by
  by_cases h : ∃ i : V, ¬SoundBelow (i+1)
  · have defn : ℒₒᵣ-predicate[V] SoundBelow := below_defined.to_definable
    obtain ⟨i,bad,prev⟩ := least_arith (P := fun i : V => ¬SoundBelow (i+1))
      (by definability) h
    refine ⟨i,?_,?_⟩
    · intro n
      by_contra! lt
      obtain ⟨j,rfl⟩ := standard_lt n lt
      exact bad (by simpa using sound_standard f large (j+1))
    · rcases zero_or_succ i with rfl | ⟨a,rfl⟩
      · simpa using sound_standard f large 0
      exact not_not.mp (prev a (lt_add_one _))
  refine ⟨k,large,?_⟩
  intro x d s der ends
  have next : SoundBelow (k+1) := not_not.mp fun no => h ⟨k,no⟩
  apply next x d s der
  intro p hp
  rcases ends p hp with eq|⟨i,hi,e⟩
  · exact .inl eq
  exact .inr ⟨i,hi.trans (lt_add_one _),e⟩

end Cardinals.Triples.StageUnion
end
