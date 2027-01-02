module

public import Cardinals.Triples.StageReflection
public import Cardinals.Triples.SequenceStrongCatalogue
public import Cardinals.Triples.ConstructSemantics

/-! Express the inner iteration by a definable relation in the ambient model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open Iteration

set_option maxHeartbeats 2000000

variable {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭]

variable (level : ℕ)

def StageSuccess (κ : W) :=
  Stage level κ κ ∧ (∀ a ∈ κ, ∃ y ∈ κ, a ∈ y ∧ Stage level y y) ∧
    ∀ D : W, Club κ D → ∀ a ∈ κ, ∃ y ∈ D, a ∈ y ∧ Stage level y y

def stageSuccessDef : SetTheorySemisentence 1 :=
  “k. !(Iteration.test strongThroughDef allSets level) k k ∧
    (∀ a ∈ k, ∃ y ∈ k, a ∈ y ∧ !(Iteration.test strongThroughDef allSets level) y y) ∧
    ∀ D, !Club.dfn k D → ∀ a ∈ k, ∃ y ∈ D, a ∈ y ∧ !(Iteration.test strongThroughDef allSets level) y y”

@[simp] theorem stageSuccess_iff (κ : W) :
    (W ⊧/![κ] (stageSuccessDef level)) ↔ StageSuccess level κ := by
  simp [stageSuccessDef,StageSuccess,Stage]

/-- There are unboundedly many κ satisfying the
iteration through κ and reflecting the diagonal to every club. -/
def stageAssertion : SetTheorySentence :=
  ∀¹ (“a. !IsOrdinal.dfn a → ∃ k, a ∈ k ∧ !(stageSuccessDef level) k” : SetTheorySemisentence 1)

theorem stageAssertion_iff :
    (W↓[ℒₛₑₜ] ⊧ stageAssertion level) ↔ ∀ a : W, IsOrdinal a → ∃ κ : W, a ∈ κ ∧ StageSuccess level κ := by
  simp [stageAssertion]


theorem stageAssertion_zero : stageAssertion 0 = strongAssertion := rfl

theorem stageAssertion_one : stageAssertion 1 = secondAssertion := rfl

theorem previous_stage {κ : W} (hit : Stage (level+1) κ κ) : Stage level κ κ := by
  obtain ⟨R,p,s⟩ := (test_succ _ _ level _ _).mp hit
  exact (s _ _ p).1

theorem previous_assertion (h : W↓[ℒₛₑₜ] ⊧ stageAssertion (level+1)) :
    W↓[ℒₛₑₜ] ⊧ stageAssertion level := by
  apply (stageAssertion_iff level).mpr
  intro a oa
  obtain ⟨κ,ak,hit,unb,clubs⟩ := (stageAssertion_iff _).mp h a oa
  refine ⟨κ,ak,previous_stage level hit,?_,?_⟩
  · intro i hi
    obtain ⟨y,hy,iy,t⟩ := unb i hi
    exact ⟨y,hy,iy,previous_stage level t⟩
  intro D club i hi
  obtain ⟨y,hy,iy,t⟩ := clubs D club i hi
  exact ⟨y,hy,iy,previous_stage level t⟩

namespace InnerClub

open OrdinalRun StageReflection

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {C : V → Prop} [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  (c : InnerClub C) (defC : ℒₛₑₜ-predicate C)
  {σ : SetTheorySemisentence 2} (h : Functional V σ)
  (values : ∀ x : V, C x → ∃ b : V, At σ b x)

include c defC h values

theorem stage_of_success {κ : World C} (ok : V ⊧/![κ.val] (success level σ)) :
    StageSuccess level κ := by
  have cert (x : V) (hx : C x) := (h.certified_iff _).mpr (values _ hx)
  obtain ⟨_,hit,unb,diag⟩ := (success_iff level h _).mp ok
  refine ⟨c.stage defC cert level _ hit,?_,?_⟩
  · intro a ha
    obtain ⟨y,hy,ay,t⟩ := unb a.val ha
    obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hy
    exact ⟨z,hz,ay,c.stage defC cert level _ t⟩
  intro D club a ha
  obtain ⟨y,hy,ay,t⟩ := diag D.val (values _ D.property) ((c.club_iff _ _).mpr club) a.val ha
  obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hy
  exact ⟨z,hz,ay,c.stage defC cert level _ t⟩

theorem unbounded_stage (ok : V↓[ℒₛₑₜ] ⊧ assertion level σ) :
    ∀ a : World C, IsOrdinal a → ∃ κ : World C, a ∈ κ ∧ StageSuccess level κ := by
  intro a oa
  obtain ⟨k,ak,y⟩ := (above_iff level σ _).mp ((assertion_iff level σ).mp ok a.val) ((c.ordinal_iff _).mpr oa)
  obtain ⟨_,hit,_⟩ := (success_iff level h _).mp y
  obtain ⟨R,p,s⟩ := certified_base hit
  exact ⟨⟨k,c.ord _ (s _ _ p).1.1⟩,ak,c.stage_of_success level defC h values y⟩

theorem models_stage (ok : V↓[ℒₛₑₜ] ⊧ assertion level σ) :
    (World C)↓[ℒₛₑₜ] ⊧ stageAssertion level :=
  (stageAssertion_iff level).mpr (c.unbounded_stage level defC h values ok)

end InnerClub

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {ops : List Operation} (h : ClosedList V ops)

local notation "𝒲" => World (Member (V := V) ops)

include h in
theorem ClosedList.models_stage [𝒲↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    (ok : V↓[ℒₛₑₜ] ⊧ StageReflection.assertion level (Catalogue.step (program ops))) :
    𝒲↓[ℒₛₑₜ] ⊧ stageAssertion level :=
  h.innerClub.models_stage level (Catalogue.listed_def _) (Catalogue.functional (deterministic ops))
    (fun _ hx => hx) ok

end Cardinals.Triples.Construct
end
