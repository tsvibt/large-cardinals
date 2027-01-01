module

public import Cardinals.Triples.SelectionCommon
public import Cardinals.Triples.SelectedSigns

/-!
# Requests for tuples of names, with optional denial

Request ⟪0,c⟫ asks for a qualified witness to the premises of c, or for
c itself. Request ⟪1,r⟫ asks for a record and has no denial alternative.
A tuple is one internal code. Its finite package includes the declarations
and all the required qualifications, even when its arity is nonstandard.
No other tokens may enter the history at this step.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

structure Requests (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  need : M → M
  eligible : M → M → Prop
  package : M → M → M
  needDef : ℒₒᵣ-function₁ need
  eligibleDef : ℒₒᵣ-relation eligible
  packageDef : ℒₒᵣ-function₂ package

namespace Requests
variable (Q : Requests M) (T : Trials M)

def solves (r s t : M) : Prop :=
  Extends (Q.need r) s ∧
    ((∃ c, r = ⟪0,c⟫ ∧ t = insert c s) ∨
      ∃ z, Q.eligible r z ∧ t = s ∪ Q.package r z)

theorem solves_def : ℒₒᵣ-relation₃ Q.solves := by
  have := Q.needDef
  have := Q.eligibleDef
  have := Q.packageDef
  have : ℒₒᵣ-function₂[M] pair := FFL.FirstOrder.Defined.to_definable ⟨pair_defined.df⟩
  have : ℒₒᵣ-function₂[M] insert := FFL.FirstOrder.Defined.to_definable ⟨insert_defined.df⟩
  have : ℒₒᵣ-function₂[M] (· ∪ ·) := FFL.FirstOrder.Defined.to_definable ⟨union_defined.df⟩
  unfold solves
  apply Definable.and
  · apply DefinableRel.comp (P := Extends)
    · apply DefinableFunction₁.comp (F := Q.need)
      infer_instance
    · infer_instance
  apply Definable.or
  · apply Definable.exs
    apply Definable.and
    · apply DefinableRel.comp (P := Eq)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    · apply DefinableRel.comp (P := Eq)
      · infer_instance
      apply DefinableFunction₂.comp (F := insert) <;> infer_instance
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := Q.eligible) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · infer_instance
  apply DefinableFunction₂.comp (F := fun x y : M => x ∪ y)
  · infer_instance
  · apply DefinableFunction₂.comp (F := Q.package) <;> infer_instance

def plan : Plan M where
  toTrials := T
  solved := Q.solves
  solvedDef := Q.solves_def

abbrev chosen (s : M) : M → Prop := (Q.plan T).selected s

def Answer (r : M) (S : M → Prop) : Prop :=
  ∃ z, Q.eligible r z ∧ ∀ p ∈ Q.package r z, S p

/-- An open extension by any suitable package, or by the denial token
for a command. This requirement is local to an individual condition. -/
def Possible (r u : M) : Prop :=
  (∃ c, r = ⟪0,c⟫ ∧ T.Open (insert c u)) ∨
    ∃ z, Q.eligible r z ∧ T.Open (u ∪ Q.package r z)

theorem meet {s r : M} (hs : T.Open s)
    (ready : ∀ p ∈ Q.need r, Q.chosen T s p)
    (localStep : ∀ u, T.Open u → Extends (Q.need r) u → Q.Possible T r u) :
    (∃ c, r = ⟪0,c⟫ ∧ Q.chosen T s c) ∨ Q.Answer r (Q.chosen T s) := by
  have dense : ∀ u, T.Open u → Extends (Q.need r) u →
      ∃ v, (Q.plan T).option r u v := by
    intro u hu inc
    rcases localStep u hu inc with ⟨c,eq,g⟩ | ⟨z,hz,g⟩
    · exact ⟨_,fun _ h => mem_bitInsert_iff.mpr (.inr h),g,inc,.inl ⟨c,eq,rfl⟩⟩
    · exact ⟨_,fun _ h => mem_cup_iff.mpr (.inl h),g,inc,.inr ⟨z,hz,rfl⟩⟩
  obtain ⟨i,_,cases⟩ := (Q.plan T).fair hs ready dense
  rcases cases with ⟨c,eq,h⟩ | ⟨z,hz,h⟩
  · exact .inl ⟨c,eq,i+1,by rw [h]; simp⟩
  · exact .inr ⟨z,hz,fun p hp => ⟨i+1,by rw [h]; simp [hp]⟩⟩

/-- A recording request needs only one open extension, with no second
alternative. The name can depend on the current finite condition. -/
theorem record {s r : M} (hs : T.Open s)
    (ready : ∀ p ∈ Q.need ⟪1,r⟫, Q.chosen T s p)
    (step : ∀ u, T.Open u → Extends (Q.need ⟪1,r⟫) u →
      ∃ z, Q.eligible ⟪1,r⟫ z ∧ T.Open (u ∪ Q.package ⟪1,r⟫ z)) :
    Q.Answer ⟪1,r⟫ (Q.chosen T s) := by
  rcases Q.meet T hs ready (fun u hu inc => .inr (step u hu inc)) with ⟨c,eq,_⟩ | ok
  · have bad := congrArg pi₁ eq
    simp at bad
  exact ok

end Requests
end Cardinals.Triples.Selection
end
