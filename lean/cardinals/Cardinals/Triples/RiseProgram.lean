module

public import Cardinals.Triples.SelectionRequests
public import Cardinals.Triples.InternalCommandsBound
public import Foundation.FirstOrder.Arithmetic.HFS.Vec

/-!
# Requests for an initial name and for a larger name

With declaration tag zero, the first scheduled command is itself
the declaration of slot zero. Reserve its request and one family
of record requests. The record takes one previously declared input
and returns a declaration together with a strict comparison.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection.Bounded.Store.Rise
open Language Classical

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem pair_zero : ⟪(0 : M),0⟫ = 0 := by
  simpa only [pi₁_zero,pi₂_zero] using (pair_unpair (0 : M))

/-- The initial request has only the command alternative. Its
openness at the empty condition guarantees a nonempty domain,
without assuming that a later request could always add a first name. -/
theorem first {Q : Requests M} {T : Trials M}
    (need : Q.need 0 = ∅) (none : ∀ z, ¬Q.eligible 0 z)
    (start : T.Open (insert 0 ∅)) : Q.chosen T ∅ 0 := by
  let P := Q.plan T
  have step := P.stage_step ∅ 0
  rw [P.stage_zero] at step
  unfold Plan.allowed at step
  rw [pi₁_zero] at step
  have option : P.option 0 ∅ (insert 0 ∅) :=
    ⟨fun _ h => (mem_bitInsert_iff.mpr (.inr h)),start,
      by rw [need]; exact Extends.refl ∅,.inl ⟨0,pair_zero.symm,rfl⟩⟩
  refine ⟨0+1,?_⟩
  rcases step with ⟨_,_,_,(⟨c,e,added⟩ | ⟨z,hz,_⟩)⟩ | ⟨_,no⟩
  · have ec : (0 : M) = c := by simpa only [pi₂_zero,pi₂_pair] using congrArg pi₂ e
    change (0 : M) ∈ P.stage ∅ (0+1)
    rw [added]
    exact mem_bitInsert_iff.mpr (.inl ec)
  · exact (none z hz).elim
  exact (no ⟨_,option⟩).elim

local instance insert_fn : ℒₒᵣ-function₂[M] insert :=
  FFL.FirstOrder.Defined.to_definable ⟨insert_defined.df⟩

def key (r : M) := π₁ r = 1 ∧ π₁ (π₂ r) = 0

theorem key_def : ℒₒᵣ-predicate[M] key := by unfold key; definability

def require (r : M) : M := insert ⟪0,π₂ (π₂ r)⟫ ∅

theorem require_def : ℒₒᵣ-function₁[M] require := by
  unfold require
  apply DefinableFunction₂.comp (F := insert)
  · apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

def need (Q : Requests M) (r : M) : M :=
  if r = 0 then ∅ else if key r then require r else Q.need r

def give (lt : M → M → M) (r z : M) : M :=
  insert ⟪0,z⟫ (insert (lt (π₂ (π₂ r)) z) ∅)

theorem need_def (Q : Requests M) : ℒₒᵣ-function₁ (need Q) := by
  have := key_def (M := M)
  have := require_def (M := M)
  have := Q.needDef
  have d : ℒₒᵣ-relation[M] (fun y r => (r = 0 → y = ∅) ∧
      (r ≠ 0 → (key r → y = require r) ∧ (¬key r → y = Q.need r))) := by
    definability
  apply d.of_iff
  intro v
  change v 0 = need Q (v 1) ↔ _
  by_cases e : v 1 = 0
  · simp [need,e]
  by_cases h : key (v 1) <;> simp [need,e,h]

theorem give_def {lt : M → M → M} (dt : ℒₒᵣ-function₂ lt) :
    ℒₒᵣ-function₂ (give lt) := by
  unfold give
  apply DefinableFunction₂.comp (F := insert)
  · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableFunction₂.comp (F := insert)
  · apply DefinableFunction₂.comp (F := lt)
    · apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  infer_instance

def install (Q : Requests M) (lt : M → M → M) (dt : ℒₒᵣ-function₂ lt) :
    Requests M where
  need := need Q
  eligible r z := r ≠ 0 ∧ (key r ∨ Q.eligible r z)
  package r z := if key r then give lt r z else Q.package r z
  needDef := need_def Q
  eligibleDef := by
    have := Q.eligibleDef
    have := key_def (M := M)
    definability
  packageDef := by
    have := Q.packageDef
    have := give_def dt
    have := key_def (M := M)
    have d : ℒₒᵣ-relation₃[M] (fun y r z => (key r → y = give lt r z) ∧
        (¬key r → y = Q.package r z)) := by definability
    apply d.of_iff
    intro v
    change v 0 = (if key (v 1) then _ else _) ↔ _
    by_cases h : key (v 1) <;> simp [h]

variable (Q : Requests M) {lt : M → M → M} (dt : ℒₒᵣ-function₂ lt)

theorem other {r : M} (nz : r ≠ 0) (h : ¬key r) :
    (install Q lt dt).need r = Q.need r ∧
    (∀ z, (install Q lt dt).eligible r z ↔ Q.eligible r z) ∧
    ∀ z, (install Q lt dt).package r z = Q.package r z := by
  simp [install,need,nz,h]

theorem initial :
    (install Q lt dt).need 0 = ∅ ∧ ∀ z, ¬(install Q lt dt).eligible 0 z := by
  simp [install,need]

theorem record (i : M) :
    (install Q lt dt).need ⟪1,0,i⟫ = insert ⟪0,i⟫ ∅ ∧
    (∀ z, (install Q lt dt).eligible ⟪1,0,i⟫ z) ∧
    ∀ z, (install Q lt dt).package ⟪1,0,i⟫ z = insert ⟪0,z⟫ (insert (lt i z) ∅) := by
  have nz : ⟪1,0,i⟫ ≠ 0 := fun e => _root_.one_ne_zero (by
    simpa only [pi₁_zero,pi₁_pair] using congrArg pi₁ e)
  simp [install,need,require,give,key,nz]

end Cardinals.Triples.Selection.Bounded.Store.Rise
end
