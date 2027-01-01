module

public import Cardinals.Triples.SecondReflection
public import Cardinals.Triples.SequenceStrongCatalogue
public import Cardinals.Triples.ConstructSemantics

/-! Express the inner iteration by a definable relation in the ambient model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open Iteration

set_option maxHeartbeats 2000000

variable {V : Type} [SetStructure V] {C : V → Prop}


def allSets : SetTheorySemisentence 1 := “x. x = x”

abbrev SecondThrough [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] : V → V → Prop := Through strongThroughDef allSets

def secondThroughDef := Iteration.throughDef strongThroughDef allSets

section
variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] {κ α : V}

@[simp] theorem secondThrough_iff (κ α : V) :
    (V ⊧/![κ,α] secondThroughDef) ↔ SecondThrough κ α :=
  Iteration.through_iff _ _ κ α

theorem SecondThrough.base (h : SecondThrough κ α) : StrongThrough κ κ := by
  obtain ⟨R,p,s⟩ := h
  exact (strongThrough_iff _ _).mp (s _ _ p).1

theorem unfold_secondThrough [IsOrdinal κ] [IsOrdinal α] :
    SecondThrough κ α ↔ StrongThrough κ κ ∧
      ∀ b ∈ α, ∀ C : V, Club κ C → ∃ y ∈ C, b ∈ y ∧ SecondThrough y b := by
  simpa [allSets,SecondThrough] using
    (Iteration.unfold_through (κ := κ) (α := α) strongThroughDef allSets)

end

/-- The additional assignment is unused in the embedded formula. -/
def SecondInside (C : V → Prop) (d x a : V) : Prop :=
  Sat C (Rewriting.emb secondThroughDef) ![x,a] (fun _ => d)

theorem secondInside_def (defC : ℒₛₑₜ-predicate C) (d : V) :
    ℒₛₑₜ-relation (SecondInside C d) := by
  apply sat_def defC (Rewriting.emb secondThroughDef) (fun x y => ![x,y]) (fun _ => d)
  intro i
  have hi : i = 0 ∨ i = 1 := by decide +revert
  rcases hi with rfl | rfl
  · exact Language.DefinableFunction.projection 0
  exact Language.DefinableFunction.projection 1

theorem secondInside_iff [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭]
    (d x a : World C) :
    SecondInside C d.val x.val a.val ↔ SecondThrough x a := by
  have h := eval_iff_sat (Rewriting.emb secondThroughDef) ![x,a] (fun _ => d)
  have e : (fun i => (![x,a] i).val) = ![x.val,a.val] := by
    funext i
    have hi : i = 0 ∨ i = 1 := by decide +revert
    rcases hi with rfl | rfl <;> rfl
  rw [e,Semiformula.eval_emb] at h
  exact h.symm.trans (secondThrough_iff _ _)

variable {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭]

def SecondSuccess (κ : W) :=
  SecondThrough κ κ ∧ (∀ a ∈ κ, ∃ y ∈ κ, a ∈ y ∧ SecondThrough y y) ∧
    ∀ D : W, Club κ D → ∀ a ∈ κ, ∃ y ∈ D, a ∈ y ∧ SecondThrough y y

def secondSuccessDef : SetTheorySemisentence 1 :=
  “k. !secondThroughDef k k ∧
    (∀ a ∈ k, ∃ y ∈ k, a ∈ y ∧ !secondThroughDef y y) ∧
    ∀ D, !Club.dfn k D → ∀ a ∈ k, ∃ y ∈ D, a ∈ y ∧ !secondThroughDef y y”

@[simp] theorem secondSuccess_iff (κ : W) :
    (W ⊧/![κ] secondSuccessDef) ↔ SecondSuccess κ := by
  simp [secondSuccessDef,SecondSuccess]

/-- There are unboundedly many secondly inaccessible κ satisfying the
iteration through κ and reflecting the diagonal to every club. -/
def secondAssertion : SetTheorySentence :=
  ∀¹ (“a. !IsOrdinal.dfn a → ∃ k, a ∈ k ∧ !secondSuccessDef k” : SetTheorySemisentence 1)

theorem secondAssertion_iff :
    (W↓[ℒₛₑₜ] ⊧ secondAssertion) ↔ ∀ a : W, IsOrdinal a → ∃ κ : W, a ∈ κ ∧ SecondSuccess κ := by
  simp [secondAssertion]

theorem SecondSuccess.strong {κ : W} (h : SecondSuccess κ) : StrongSuccess κ := by
  refine ⟨SecondThrough.base h.1,?_,?_⟩
  · intro a ha
    obtain ⟨y,hy,ay,r⟩ := h.2.1 a ha
    exact ⟨y,hy,ay,SecondThrough.base r⟩
  intro D club a ha
  obtain ⟨y,hy,ay,r⟩ := h.2.2 D club a ha
  exact ⟨y,hy,ay,SecondThrough.base r⟩

theorem strong_of_second (h : W↓[ℒₛₑₜ] ⊧ secondAssertion) : W↓[ℒₛₑₜ] ⊧ strongAssertion := by
  apply strongAssertion_iff.mpr
  intro a oa
  obtain ⟨κ,ak,hk⟩ := secondAssertion_iff.mp h a oa
  exact ⟨κ,ak,hk.strong⟩

end Cardinals.Triples.Construct
end
