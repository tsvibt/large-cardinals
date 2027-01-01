module

public import Cardinals.Triples.RecordStorePast

/-!
# A residual instruction for saved columns

Reserve one tag above the declaration, search and numerical decision
tags. All remaining instructions of the backend keep their old tests.
The new instruction requires a past with the specified request code.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.RecordStore
open Language Classical

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M} (a : Numeric.Extension n)

def tag : M := a.tag + (a.tags.decl + (a.tags.search true + a.tags.search false)) + 1

theorem tag_numeric : tag a ≠ a.tag := (le_self_add.trans_lt (lt_add_one _)).ne'

theorem tag_decl : tag a ≠ a.tags.decl :=
  ((le_trans le_self_add le_add_self).trans_lt (lt_add_one _)).ne'

theorem tag_search (b : Bool) : tag a ≠ a.tags.search b := by
  have e : a.tags.search b ≤ a.tags.search true + a.tags.search false := by
    cases b
    · exact le_add_self
    exact le_self_add
  exact ((e.trans (le_trans le_add_self le_add_self)).trans_lt (lt_add_one _)).ne'

def mark (r j : M) := ⟪tag a,r,j⟫

theorem mark_def : ℒₒᵣ-function₂ (mark a) := by unfold mark; definability

def check (w p : M) := if π₁ p = tag a then test w p else a.rest w p

theorem check_def : ℒₒᵣ-relation (check a) := by
  have := test_def (M := M)
  have := a.restDef
  have d : ℒₒᵣ-relation[M] (fun w p =>
      (π₁ p = tag a → test w p) ∧ (π₁ p ≠ tag a → a.rest w p)) := by definability
  apply d.of_iff
  intro v
  by_cases h : π₁ (v 1) = tag a <;> simp [check,h]

theorem check_local : Store.Local (check a) := by
  intro w v p eq old
  unfold check
  split
  · exact test_local w v p eq old
  exact a.locality w v p eq old

def install : Numeric.Extension n :=
  { a with rest := check a, restDef := check_def a, locality := check_local a }

theorem stable (st : Rise.Stable a) : Rise.Stable (install a) where
  decl := st.decl
  live := st.live
  move {w v} step p := by
    change check a w p → check a v p
    unfold check
    split
    · exact test_move step p
    exact st.move step p

theorem records (loc : Local a.rest) : Local (install a).rest := by
  intro w v p ch old
  change check a w p → check a v p
  unfold check
  split
  · exact test_records w v p ch old
  exact loc w v p ch old

theorem unchanged {p : M} (hp : π₁ p ≠ tag a) (w : M) :
    (install a).backend.trials.sat w p ↔ a.backend.trials.sat w p := by
  change (install a).backend.dispatch w p ↔ a.backend.dispatch w p
  simp [Backend.dispatch,Numeric.Extension.backend,Numeric.Extension.check,install,check,hp]
  exact Iff.rfl

theorem marked (w r j : M) :
    (install a).backend.trials.sat w (mark a r j) ↔ Past w r j := by
  change (install a).backend.dispatch w _ ↔ _
  rw [(install a).unchanged (by simp [mark,install,tag_numeric])]
  rw [(install a).toBackend.dispatch_other (by simp [mark,install,tag_decl])
    (fun b => by simp [mark,install,tag_search])]
  change check a w (mark a r j) ↔ _
  simp [check,mark,test]

/-- A package consisting of the past marker and any repeated old
requirements can be prepared at a cost of two edges. -/
theorem prepare_mark (st : Rise.Stable a) (loc : Local a.rest) {g i j pkg : M}
    (mem : ⟪a.tags.decl,i⟫ ∈ g) (late : g ≤ j) (r : M)
    (inside : ∀ p ∈ pkg, p = mark a r j ∨ p ∈ g) :
    Prepares (install a).backend.trials g pkg := by
  apply prepares_two (stable a st) (records a loc) mem (Extends.refl g) late 0
  intro w v t hr pr fit first second
  refine ⟨⟪r,GroundCode.current (core w),GroundCode.current (core v)⟫,?_⟩
  intro z wr p hp
  rcases inside p hp with rfl | old
  · exact (marked a _ _ _).mpr (past_of_write hr pr first second wr)
  exact wr.fits (stable a st).live (records a loc)
    (advance_fits (stable a st) second (advance_fits (stable a st) first fit)) late p old

end Cardinals.Triples.Selection.Bounded.Store.RecordStore
end
