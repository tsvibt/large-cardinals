module

public import Cardinals.Triples.Iteration
public import Cardinals.Bounds

/-! The external scheme. A derivation from the union uses just one positive
block count. The choice of that count can depend on the derivation. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Iteration
universe u v

/-- ZFC with the single proper-class axiom of block count i+1. -/
def single (i : ℕ) : SetTheory := insert (axiomAt i) 𝗭𝗙𝗖

/-- ZFC plus one proper-class axiom for every positive external block count. -/
def theory := zfcScheme axiomAt

theorem single_subset (i : ℕ) : single i ⊆ theory :=
  Set.insert_subset_iff.mpr ⟨.inr ⟨i,rfl⟩,Set.subset_union_left⟩

theorem stage_to_single {φ : SetTheorySentence} {n : ℕ}
    (d : Schemes.stage 𝗭𝗙𝗖 axiomAt n ⊢ φ) (i : ℕ) (bound : n ≤ i+1) :
    single i ⊢ φ := by
  let : 𝗘𝗤 ℒₛₑₜ ⪯ single i := Entailment.weakerThan_iff.mpr fun h =>
    Entailment.Axiomatized.weakening (show 𝗭𝗙𝗖 ⊆ single i from Set.subset_insert _ _)
      (Entailment.WeakerThan.pbl h)
  apply SetTheory.complete.{0}
  intro V _ _ ht
  obtain ⟨top,base⟩ := Semantics.ModelsSet.insert_iff.mp ht
  apply models_of_provable _ d
  apply Semantics.ModelsSet.union_iff.mpr
  refine ⟨base, models_theory_iff.mpr ?_⟩
  rintro _ ⟨j,hj,rfl⟩
  have step := axiomAt_lower (Nat.le_of_lt_succ (lt_of_lt_of_le (show j < n from hj) bound))
  exact Semantics.Imp.models_imply.mp
    (models_of_provable (models_of_subtheory base : V↓[ℒₛₑₜ] ⊧* 𝗭) step) top

theorem provable_iff {φ : SetTheorySentence} : theory ⊢ φ ↔ ∃ i, single i ⊢ φ := by
  constructor
  · intro d
    unfold theory zfcScheme at d
    rw [← Schemes.union_stage] at d
    obtain ⟨n,h⟩ := (Schemes.provable_iff (Schemes.stage_mono _ _)).mp d
    exact ⟨n,stage_to_single h n (Nat.le_succ n)⟩
  · rintro ⟨i,d⟩
    exact Entailment.Axiomatized.weakening (single_subset i) d

theorem reflection_iff :
    ArithmeticReflection theory ↔ ∀ i, ArithmeticReflection (single i) := by
  refine ⟨fun h i => h.weaken (single_subset i), ?_⟩
  intro h σ hσ d
  obtain ⟨i,di⟩ := provable_iff.mp d
  exact h i σ hσ di

/-- One external model comparison for a given index. The target need
only satisfy Zermelo theory. The source has standard ω and satisfies ZFC. -/
def Comparison (i : ℕ) : Prop :=
  ∃ (V : Type u) (_ : SetStructure V) (_ : Nonempty V) (_ : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖),
    Omega.Standard V ∧
    ∃ (W : Type v) (_ : SetStructure W) (_ : Nonempty W) (_ : W↓[ℒₛₑₜ] ⊧* 𝗭)
      (j : V → W) (k : W), Elementary j ∧ Inaccessible k ∧
      (∀ a : V, IsOrdinal a → j a ∈ k) ∧ k ∈ blocks (ofNat (i+1)) k

theorem Comparison.model {i : ℕ} (c : Comparison.{u,v} i) :
    HasStandardModel.{u} (single i) := by
  obtain ⟨V,sv,nv,zv,std,W,sw,nw,zw,j,k,hj,ik,below,pos⟩ := c
  exact ⟨V,sv,nv,zv,Semantics.ModelsSet.insert_iff.mpr
    ⟨reflect_axiomAt hj ik below i pos,zv⟩,std⟩

/-- This conclusion is external arithmetic reflection. Internalizing
the construction from F in PA is a separate task. -/
theorem reflects_of_comparisons (h : ∀ i, Comparison.{u,v} i) :
    ArithmeticReflection theory :=
  reflection_iff.mpr fun i => (h i).model.reflects

end Cardinals.Triples.Iteration
end
