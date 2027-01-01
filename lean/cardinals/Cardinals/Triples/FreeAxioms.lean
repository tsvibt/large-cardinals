module

public import Cardinals.Triples.FreeProof
public import Cardinals.Triples.LocalReflection
public import Cardinals.Triples.RowModels

/-!
# Reflection without Choice

Use the same internal proof predicate and the same interpretation on ω
for Zermelo set theory and ZF. In particular the separation and replacement
codes of a nonstandard proof do not have to be standard formulas.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.Reflection

scoped instance zermelo : (𝗭).Presentation 𝚺 1 :=
  Theory.Presentation.add basic separation

scoped instance fraenkel : (𝗭𝗙).Presentation 𝚺 1 :=
  Theory.Presentation.add zermelo replacement

def zReflection := sentence syntaxTests (proofTest 𝗭)
def zfReflection := sentence syntaxTests (proofTest 𝗭𝗙)

theorem zReflection_iff : (ℕ↓[ℒₒᵣ] ⊧ zReflection) ↔ ArithmeticReflection 𝗭 :=
  reflection_iff (Set.Subset.refl _)

theorem zfReflection_iff : (ℕ↓[ℒₒᵣ] ⊧ zfReflection) ↔ ArithmeticReflection 𝗭𝗙 :=
  reflection_iff Set.subset_union_left

theorem zReflection_piTwo : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2 zReflection := piTwo _ _
theorem zfReflection_piTwo : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 2 zfReflection := piTwo _ _

theorem consistency {T : SetTheory} [T.Presentation 𝚺 1] (base : 𝗭 ⊆ T) :
    𝗜𝚺₁ ⊢ sentence syntaxTests (proofTest T) 🡒 ∼provabilityPred T ⊥ := by
  have h := direct_local base (σ := ⊥) (by simp)
  apply Arithmetic.complete.{0}
  intro M _ _
  have a := models_of_provable (M := M) inferInstance h
  simpa [models_iff] using a

theorem z_con : 𝗜𝚺₁ ⊢ zReflection 🡒 ∼provabilityPred 𝗭 ⊥ :=
  consistency (Set.Subset.refl _)

theorem zf_con : 𝗜𝚺₁ ⊢ zfReflection 🡒 ∼provabilityPred 𝗭𝗙 ⊥ :=
  consistency Set.subset_union_left

end Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Rows.Naming
open Reflection

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {X I : Type*} {F : Rows X I} {D : Names M} {A : Logic ℒₛₑₜ M}
    {R : M → M → M → Prop} (p : F.Naming D R) (h : F.Codes)
    (B : F.Bottom) (read : D.Reads A R) (cuts : p.Cuts A)

include h B read cuts in
theorem valid_z {q : M} (hq : q ∈ (𝗭).axiomClass) : ∀ e, A.sat e q := by
  let _ : Nonempty h.World := B.nonempty h
  rcases (Theory.mem_axiomClass_union (T := 𝗕𝗦𝗧) (U := 𝗦𝗘𝗣)).mp hq with b | sp
  · obtain ⟨σ,mem,rfl⟩ := (finite_iff _ basic_finite _).mp b
    exact fun e => ((p.presents h).sentence read σ e).mpr (models_theory_iff.mp (B.basic h) σ mem)
  exact p.valid_sep h read cuts sp

include h B read cuts in
theorem valid_zf (filters : p.Filters A) (coll : p.Collection A)
    {q : M} (hq : q ∈ (𝗭𝗙).axiomClass) : ∀ e, A.sat e q := by
  rcases (Theory.mem_axiomClass_union (T := 𝗭) (U := 𝗥𝗘𝗣𝗟)).mp hq with z | rp
  · exact p.valid_z h B read cuts z
  exact p.valid_repl h read filters coll rp

end Cardinals.Triples.Selection.Rows.Naming
end
