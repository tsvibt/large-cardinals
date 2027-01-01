module

public import Cardinals.Triples.SequenceTransferRun
public import Cardinals.Triples.HeightReflection

/-! An explicit sentence for the iterated club tests along an ordinal recursion. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

open OrdinalRun TwinRegions Iteration

/-- The same step formula works in all ambient comparisons. Totality
and backward preservation of steps are not required. -/
structure UniformStep (σ : SetTheorySemisentence 2) : Prop where
  functional : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭], Functional V σ
  forward : ∀ {U W Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
    [Nonempty W] [Nonempty Q] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
    {j : U → W} {i : W → Q} {w : W} {D : Q}, AmbientPair j i w D →
    ∀ f x : W, Seq f → (W ⊧/![f,x] σ) → Q ⊧/![i f,i x] σ

namespace SequenceReflection
open Twins.ClassOrder

/-- Exactly the values of set-sized ordinal runs. -/
def cert (σ : SetTheorySemisentence 2) : SetTheorySemisentence 1 :=
  SequenceOrder.certDef (runDef σ)

def good (σ : SetTheorySemisentence 2) : SetTheorySemisentence 1 :=
  f“k. !IsOrdinal.dfn k ∧ !isω ∈ k ∧ ∀ a ∈ k, ∀ f,
    !(cert σ) f → ¬ !mapTest k a f ∧ ¬ !injTest k a f”

/-- A set of pairs supports the iteration through the requested index. -/
def through (σ : SetTheorySemisentence 2) : SetTheorySemisentence 2 :=
  f“k a. ∃ R, !kpair.dfn k a ∈ R ∧
    ∀ x d, !kpair.dfn x d ∈ R → !(good σ) x ∧
      ∀ b ∈ d, ∀ C, !(cert σ) C → !Club.dfn x C →
        ∃ y ∈ C, b ∈ y ∧ !kpair.dfn y b ∈ R”

/-- Both size exclusions are taken in the whole membership model,
for every set in V_k. -/
def size : SetTheorySemisentence 1 :=
  f“k. !Huge.UncountableCardinal.dfn k ∧ !Positive.limitDef k ∧
    ∀ X, (∃ a ∈ k, ∃ y, !Height.stageDef y a ∧ X ∈ y) →
      ¬ !CardLE.dfn k X ∧ ∀ g ∈ !function.dfn k X, !range.dfn g ≠ k”

def success (σ : SetTheorySemisentence 2) : SetTheorySemisentence 1 :=
  “k. !size k ∧ !(through σ) k k ∧
    (∀ a ∈ k, ∃ y ∈ k, a ∈ y ∧ !(through σ) y y) ∧
    ∀ C, !(cert σ) C → !Club.dfn k C →
      ∀ a ∈ k, ∃ y ∈ C, a ∈ y ∧ !(through σ) y y”

def above (σ : SetTheorySemisentence 2) : SetTheorySemisentence 1 :=
  “a. !IsOrdinal.dfn a → ∃ k, a ∈ k ∧ !(success σ) k”

/-- There are arbitrarily large such cardinals. The formula is computed
from σ alone without choosing a model or a proof of uniformity. -/
def assertion (σ : SetTheorySemisentence 2) : SetTheorySentence := ∀¹ (above σ)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {σ : SetTheorySemisentence 2} (h : Functional V σ)

theorem cert_iff (x : V) :
    (V ⊧/![x] (cert σ)) ↔ ∃ b : V, At σ b x := by
  simp [cert,At]
  constructor
  · rintro ⟨f,r,b,hb,e⟩
    exact ⟨b,f,r,hb,e⟩
  rintro ⟨b,f,r,hb,e⟩
  exact ⟨f,r,b,hb,e⟩

theorem through_iff (κ α : V) :
    (V ⊧/![κ,α] (through σ)) ↔ h.sequenceOrder.order.Through κ α :=
  h.sequenceOrder.order.through_iff κ α

theorem success_iff (κ : V) :
    (V ⊧/![κ] (success σ)) ↔ (V ⊧/![κ] size) ∧ h.sequenceOrder.order.Through κ κ ∧
      (∀ a ∈ κ, ∃ y ∈ κ, a ∈ y ∧ h.sequenceOrder.order.Through y y) ∧
      ∀ C : V, (∃ b : V, At σ b C) → Club κ C →
        ∀ a ∈ κ, ∃ y ∈ C, a ∈ y ∧ h.sequenceOrder.order.Through y y := by
  simp [success,through_iff h,cert_iff]

omit [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem forall_formula (φ : SetTheorySemisentence 1) :
    (V↓[ℒₛₑₜ] ⊧ ∀¹ φ) ↔ ∀ x : V, V ⊧/![x] φ := Iff.rfl

omit [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem assertion_iff (σ : SetTheorySemisentence 2) :
    (V↓[ℒₛₑₜ] ⊧ assertion σ) ↔ ∀ x : V, V ⊧/![x] (above σ) :=
  forall_formula (above σ)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem above_iff (σ : SetTheorySemisentence 2) (x : V) :
    (V ⊧/![x] (above σ)) ↔ (IsOrdinal x → ∃ κ : V, x ∈ κ ∧ V ⊧/![κ] (success σ)) := by
  simp [above]

end SequenceReflection

end Cardinals.Triples
end
