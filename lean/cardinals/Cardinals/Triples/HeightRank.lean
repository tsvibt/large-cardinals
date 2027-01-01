module

public import Cardinals.Triples.HeightCardinal
public import Foundation.FirstOrder.SetTheory.TransitiveClosure

/-! An internal rank hierarchy in ZF and its preservation by elementary embeddings. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Height

set_option maxHeartbeats 2500000

variable {W : Type*} [SetStructure W] [Nonempty W]
  [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

open FFL.FirstOrder.SetTheory.Replacement

/-- The recursion returns V_(a+1) at a. Its union over indices below a
is V_a. This is the same step as Huge.stage, here without Choice. -/
def step (f : W) := ℘ (⋃ˢ range f)

instance step_definable : ℒₛₑₜ-function₁ (step : W → W) := by unfold step; definability

def stage : W → W := transfiniteRec (step : W → W) step_definable

instance stage_definable : ℒₛₑₜ-function₁ (stage : W → W) := transfiniteRec_definable _

theorem mem_stage {a : W} (o : IsOrdinal a) (x : W) :
    x ∈ stage a ↔ ∀ y ∈ x, ∃ b ∈ a, y ∈ stage b := by
  rw [show stage a = _ from transfiniteRec_spec step step_definable ⟨a,o⟩,step,mem_power_iff]
  simp [subset_def,mem_sUnion_iff,mem_range_iff,stage]

/-- The defining formula with no parameters, valid in every model of ZF. -/
def stageDef : SetTheorySemisentence 2 :=
  f“x a. ∃ f, (!seq.dfn f ∧ ∀ b ∈ !lh.dfn f, ∀ y,
    !kpair.dfn b y ∈ f ↔ y = !power.dfn (!sUnion.dfn (!range.dfn (!restrict.dfn f b)))) ∧
    !lh.dfn f = a ∧ x = !power.dfn (!sUnion.dfn (!range.dfn f))”

theorem eval_stageDef {a : W} (o : IsOrdinal a) (x : W) :
    (W ⊧/![x,a] stageDef) ↔ x = stage a := by
  have desc : (W ⊧/![x,a] stageDef) ↔ ∃ f : W, IsAttempt step f ∧ lh f = a ∧ x = step f := by
    simp [stageDef,IsAttempt,step]
  rw [desc,stage,transfiniteRec,ite_eq_left o]
  let α : SetTheory.Ordinal W := ⟨a,o⟩
  have att := replAttemptOrEmpty_aux step step_definable α
  have len := lh_replAttemptOrEmpty_eq step step_definable α
  constructor
  · rintro ⟨f,hf,hl,hx⟩
    rw [hx,IsAttempt.isAttempt_unique (α := α) hf att hl len]
  exact fun e => ⟨_,att,len,e⟩

theorem map_stage {U : Type*} [SetStructure U] [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {j : U → W} (hj : Elementary j) {a : U} (o : IsOrdinal a) :
    j (stage a) = stage (j a) := by
  apply (eval_stageDef ((hj.ordinal_iff _).mp o) _).mp
  have t := (hj stageDef ![stage a,a]).mp ((eval_stageDef o _).mpr rfl)
  simpa only [Function.comp_def,Matrix.comp_vecCons',Matrix.empty_eq] using t

/-- The rank-bounded sets form V_a. -/
def level (a : W) := ⋃ˢ (repl stage stage_definable a)

theorem mem_level {a x : W} : x ∈ level a ↔ ∃ b ∈ a, x ∈ stage b := by
  simp [level,mem_sUnion_iff]

theorem stage_eq_power {a : W} (o : IsOrdinal a) : stage a = ℘ (level a) := by
  ext x
  simp only [mem_stage o,mem_power_iff,subset_def,mem_level]

end Cardinals.Triples.Height
end
