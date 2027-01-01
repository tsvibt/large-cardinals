module

public import Cardinals.Triples.BoundedInstall

/-!
# Coding numerical request keys and prerequisites

The request for (tag,c,b,names) needs one declaration for b
and each parameter. Its package at index i has two tests.
All maps are total on malformed codes as well.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

namespace Bounded.Store

attribute [local instance] nth_fn len_fn
local instance insert_fn : ℒₒᵣ-function₂[M] insert :=
  FFL.FirstOrder.Defined.to_definable ⟨insert_defined.df⟩

theorem declarations_exist (decl names : M) :
    ∃ s : M, ∀ p, p ∈ s ↔ ∃ i < len names, p = ⟪decl,names.[i]⟫ :=
  finite_range (f := fun i => ⟪decl,names.[i]⟫) (by definability) _

def declarations (decl names : M) : M := Classical.choose (declarations_exist decl names)

theorem declarations_spec (decl names p : M) :
    p ∈ declarations decl names ↔ ∃ i < len names, p = ⟪decl,names.[i]⟫ :=
  Classical.choose_spec (declarations_exist decl names) p

theorem declarations_def (decl : M) : ℒₒᵣ-function₁ (declarations decl) := by
  have d : ℒₒᵣ-relation[M] (fun a names =>
      ∀ p, p ∈ a ↔ ∃ i < len names, p = ⟪decl,names.[i]⟫) := by
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel.comp (P := (· < ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := len); infer_instance
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := nth) <;> infer_instance
  apply d.of_iff
  intro v
  change v 0 = declarations decl (v 1) ↔ _
  constructor
  · intro h p
    rw [h]
    exact declarations_spec _ _ _
  intro h
  exact mem_ext fun p => (h p).trans (declarations_spec _ _ _).symm

theorem declarations_vec {k : ℕ} (decl : M) (ρ : Fin k → M) (p : M) :
    p ∈ declarations decl (matrixToVec ρ) ↔ ∃ j, p = ⟪decl,ρ j⟫ := by
  rw [declarations_spec,matrixToVec_len]
  constructor
  · rintro ⟨i,hi,e⟩
    obtain ⟨j,rfl⟩ := eq_fin_of_lt_nat hi
    exact ⟨j,by rwa [matrixToVec_nth] at e⟩
  rintro ⟨j,rfl⟩
  exact ⟨j,by exact_mod_cast j.isLt,by rw [matrixToVec_nth]⟩

/-- Full record code r = (1,tag,c,b,names). -/
def inputs (decl r : M) := insert ⟪decl,π₁ (tail 3 r)⟫ (declarations decl (tail 4 r))

def output (decl r i : M) : M :=
  insert ⟪decl,i⟫ (insert
    (token (π₁ (tail 1 r)) (π₁ (tail 2 r)) (π₁ (tail 3 r)) i (tail 4 r)) ∅)

theorem inputs_def (decl : M) : ℒₒᵣ-function₁ (inputs decl) := by
  have := declarations_def decl
  have := tail_def (M := M) 3
  have := tail_def (M := M) 4
  unfold inputs
  definability

theorem output_def (decl : M) : ℒₒᵣ-function₂ (output decl) := by
  have := tail_def (M := M) 1
  have := tail_def (M := M) 2
  have := tail_def (M := M) 3
  have := tail_def (M := M) 4
  unfold output token
  apply DefinableFunction₂.comp (F := insert)
  · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableFunction₂.comp (F := insert)
  · apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := tail 1); infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := tail 2); infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := tail 3); infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₁.comp (F := tail 4); infer_instance
  infer_instance

structure Tags (M : Type*) where
  decl : M
  search : Bool → M
  distinct : search false ≠ search true
  separate : ∀ pos, decl ≠ search pos

def Tagged (t : Tags M) (r : M) :=
  π₁ r = 1 ∧ (π₁ (π₂ r) = t.search true ∨ π₁ (π₂ r) = t.search false)

theorem tagged_def (t : Tags M) : ℒₒᵣ-predicate (Tagged t) := by
  unfold Tagged
  definability

theorem tagged_key (t : Tags M) (pos : Bool) (c b e : M) :
    Tagged t ⟪1,t.search pos,c,b,e⟫ := by
  cases pos <;> simp [Tagged]

end Bounded.Store

end Cardinals.Triples.Selection
end
