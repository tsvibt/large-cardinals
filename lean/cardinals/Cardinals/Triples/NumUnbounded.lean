module

public import Cardinals.Triples.SepCompact
public import Foundation.FirstOrder.Arithmetic.TA.Nonstandard

/-!
# Arithmetic completeness restricted to sources above all standard codes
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

namespace Profile.Bottom



/- This adapts the compactness argument of Foundation.FirstOrder.Arithmetic.TA.Nonstandard
to arbitrary model theories in place of true arithmetic. -/
namespace Unbounded

local notation "Lstar" => withStar

def extension (T : ArithmeticTheory) (k : ℕ) : Theory Lstar :=
  𝗘𝗤 Lstar ∪ (FFL.FirstOrder.Semiformula.lMap (Language.Hom.add₁ _ _) '' T) ∪ starUnbounded k

theorem cumulative (T : ArithmeticTheory) : Cumulative (extension T) := by
  intro k
  exact Set.union_subset_union_right _ <|
    Set.range_subset_range_iff_exists_comp.mpr ⟨Fin.castSucc, by simp [Function.comp_def]⟩

theorem finite {U : Type} [ORingStructure U] [U↓[ℒₒᵣ] ⊧* 𝗣𝗔] {T : ArithmeticTheory}
    (h : U↓[ℒₒᵣ] ⊧* T) (k : ℕ) : Satisfiable (extension T k) := by
  let : Tarski.Structure Language.unit U :=
    { func := fun _ ⟨⟨⟩⟩ _ => (k : U)
      rel := fun _ r _ => PEmpty.elim r }
  have : Tarski.Structure.Zero Lstar U := ⟨rfl⟩
  have : Tarski.Structure.One Lstar U := ⟨rfl⟩
  have : Tarski.Structure.Add Lstar U := ⟨fun _ _ => rfl⟩
  have : Tarski.Structure.Eq Lstar U := ⟨fun _ _ => Iff.rfl⟩
  have : Tarski.Structure.LT Lstar U := ⟨fun _ _ => Iff.rfl⟩
  have hu : U↓[Lstar] ⊧* starUnbounded k := by
    have aux (i : Fin k) : (i.val : U) < Semiterm.Operator.Star.star.val (L := Lstar) ![] :=
      Nat.cast_lt.mpr i.isLt
    simp [starUnbounded,aux]
  have he : U↓[Lstar] ⊧* (𝗘𝗤 Lstar) := inferInstance
  apply satisfiable_intro U
  refine Semantics.ModelsSet.union_iff.mpr ⟨Semantics.ModelsSet.union_iff.mpr ⟨he,?_⟩,hu⟩
  apply models_theory_iff.mpr
  rintro _ ⟨φ,hφ,rfl⟩
  exact FFL.FirstOrder.Semiformula.models_lMap.mpr (models_theory_iff.mp h φ hφ)


theorem extend {U : Type} [ORingStructure U] [U↓[ℒₒᵣ] ⊧* 𝗣𝗔] {T : ArithmeticTheory}
    (h : U↓[ℒₒᵣ] ⊧* T) (base : 𝗣𝗔 ⊆ T) :
    ∃ (B : Type) (_ : ORingStructure B) (_ : B↓[ℒₒᵣ] ⊧* 𝗣𝗔),
      (B↓[ℒₒᵣ] ⊧* T) ∧ ∃ k : B, ∀ i : ℕ, (i : B) ≤ k := by
  have sat : Satisfiable (⋃ k, extension T k) :=
    (Compact.compact_cumulative (cumulative T)).mpr (finite h)
  have : 𝗘𝗤 Lstar ⪯ (⋃ k, extension T k) :=
    Entailment.WeakerThan.ofSubset <| Set.subset_iUnion_of_subset 0
      (Set.subset_union_of_subset_left (by simp) _)
  let B := ModelOfSatEq sat
  have all : B↓[Lstar] ⊧* ⋃ k, extension T k := ModelOfSatEq.models sat
  have ht : B↓[ℒₒᵣ] ⊧* T := by
    have sub : B↓[Lstar] ⊧* FFL.FirstOrder.Semiformula.lMap (Language.Hom.add₁ _ _) '' T :=
      Semantics.ModelsSet.of_subset all
        (Set.subset_iUnion_of_subset 0 <| Set.subset_union_of_subset_left (by simp) _)
    apply models_theory_iff.mpr
    intro σ hσ
    let str : Tarski.Structure ℒₒᵣ B :=
      (ModelOfSatEq.struc sat).lMap (Language.Hom.add₁ ℒₒᵣ Language.unit)
    have e : str = standardModel B := by
      have : Tarski.Structure.Zero ℒₒᵣ B := ⟨rfl⟩
      have : Tarski.Structure.One ℒₒᵣ B := ⟨rfl⟩
      have : Tarski.Structure.Add ℒₒᵣ B := ⟨fun _ _ => rfl⟩
      have : Tarski.Structure.Mul ℒₒᵣ B := ⟨fun _ _ => rfl⟩
      have : Tarski.Structure.Eq ℒₒᵣ B := ⟨fun _ _ => by
        simp [FFL.FirstOrder.Semiformula.Operator.val, FFL.FirstOrder.Semiformula.Operator.Eq.sentence_eq,
          Matrix.fun_eq_vec_two]⟩
      have : Tarski.Structure.LT ℒₒᵣ B := ⟨fun _ _ => Iff.rfl⟩
      exact standardModel_unique _ _
    have hold : str.toStruc ⊧ σ := FFL.FirstOrder.Semiformula.models_lMap.mp
      (sub.models _ (Set.mem_image_of_mem _ hσ))
    exact e ▸ hold
  have pa : B↓[ℒₒᵣ] ⊧* 𝗣𝗔 := Semantics.ModelsSet.of_subset ht base
  let v : B := Semiterm.Operator.Star.star.val (L := Lstar) ![]
  refine ⟨B,inferInstance,pa,ht,v,fun i => ?_⟩
  have hv : B↓[Lstar] ⊧ (“!!(Semiterm.Operator.numeral Lstar i) < ⋆” : Sentence Lstar) :=
    all.models _ <| Set.mem_iUnion_of_mem (i+1)
      <| Set.mem_union_right _ <| Set.mem_range_self (Fin.last i)
  exact (show (i : B) < v by simpa using! hv).le

theorem complete {σ : ArithmeticSentence}
    (h : ∀ (B : Type) [ORingStructure B] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔] (k : B),
      (∀ i : ℕ, (i : B) ≤ k) → B↓[ℒₒᵣ] ⊧ σ) : 𝗣𝗔 ⊢ σ := by
  apply Arithmetic.complete.{0}
  intro U _ _
  by_contra bad
  have t : U↓[ℒₒᵣ] ⊧* insert (∼σ) 𝗣𝗔 :=
    Semantics.ModelsSet.insert_iff.mpr ⟨by simpa [models_iff] using bad,inferInstance⟩
  obtain ⟨B,_,_,ht,k,big⟩ := extend t (Set.subset_insert _ _)
  have no : ¬(B↓[ℒₒᵣ] ⊧ σ) := by
    simpa [models_iff] using (Semantics.ModelsSet.insert_iff.mp ht).1
  exact no (h B k big)

end Unbounded

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
