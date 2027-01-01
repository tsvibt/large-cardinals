module

public import Cardinals.Triples.RecordStoreMarker

/-!
# Selecting a past-column marker

Request ⟪1,tag,g,r⟫ waits for declaration zero and the requirements g.
Its package is the token specifying r and the chosen record slot.
The same selection still processes numerical decisions, larger names
and bounded searches. This package does not assert qualification.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.RecordStore
open Language Classical IsMapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
  (a : Numeric.Extension n) (Q : Requests M)

def active (q : M) := π₁ q = 1 ∧ π₁ (π₂ q) = tag a

theorem active_def : ℒₒᵣ-predicate (active a) := by unfold active; definability

def require (q : M) : M := insert ⟪a.tags.decl,0⟫ (π₁ (tail 2 q))

def give (q j : M) : M := insert (mark a (tail 3 q) j) ∅

local instance insert_fn : ℒₒᵣ-function₂[M] insert :=
  FFL.FirstOrder.Defined.to_definable ⟨insert_defined.df⟩

theorem require_def : ℒₒᵣ-function₁ (require a) := by
  have := tail_def (M := M) 2
  unfold require
  definability

theorem give_def : ℒₒᵣ-function₂ (give a) := by
  have := tail_def (M := M) 3
  have := mark_def a
  unfold give
  apply DefinableFunction₂.comp (F := insert)
  · apply DefinableFunction₂.comp (F := mark a)
    · apply DefinableFunction₁.comp (F := tail 3); infer_instance
    infer_instance
  infer_instance

def program : Requests M where
  need q := if active a q then require a q else Q.need q
  eligible q j := active a q ∨ Q.eligible q j
  package q j := if active a q then give a q j else Q.package q j
  needDef := by
    have := active_def a
    have := require_def a
    have := Q.needDef
    have d : ℒₒᵣ-relation[M] (fun y q => (active a q → y = require a q) ∧
        (¬active a q → y = Q.need q)) := by definability
    apply d.of_iff
    intro v
    change v 0 = (if active a (v 1) then _ else _) ↔ _
    by_cases h : active a (v 1) <;> simp [h]
  eligibleDef := by
    have := active_def a
    have := Q.eligibleDef
    apply Definable.or
    · apply DefinablePred.comp (P := active a); infer_instance
    apply DefinableRel.comp (P := Q.eligible) <;> infer_instance
  packageDef := by
    have := active_def a
    have := give_def a
    have := Q.packageDef
    have d : ℒₒᵣ-relation₃[M] (fun y q j => (active a q → y = give a q j) ∧
        (¬active a q → y = Q.package q j)) := by definability
    apply d.of_iff
    intro v
    change v 0 = (if active a (v 1) then _ else _) ↔ _
    by_cases h : active a (v 1) <;> simp [h]

theorem inactive {q : M} (h : ¬active a q) :
    (program a Q).need q = Q.need q ∧
    (∀ j, (program a Q).eligible q j ↔ Q.eligible q j) ∧
    ∀ j, (program a Q).package q j = Q.package q j := by
  simp [program,h]

abbrev requests := Rise.requests (install a) (program a Q)
abbrev trials := (install a).backend.trials

theorem request (e : a.tags.decl = 0) (g r : M) :
    (requests a Q).need ⟪1,tag a,g,r⟫ = insert ⟪a.tags.decl,0⟫ g ∧
    (∀ j, (requests a Q).eligible ⟪1,tag a,g,r⟫ j) ∧
    ∀ j, (requests a Q).package ⟪1,tag a,g,r⟫ j = insert (mark a r j) ∅ := by
  have nz : ⟪1,tag a,g,r⟫ ≠ 0 := fun u => _root_.one_ne_zero (by
    simpa only [pi₁_zero,pi₁_pair] using congrArg pi₁ u)
  have pos : tag a ≠ 0 := e ▸ tag_decl a
  have b := Store.other (install a).tags
    ((install a).requests (Rise.input (install a) (program a Q))) (r := ⟪1,tag a,g,r⟫)
      (by simp [Tagged,install,tag_search])
  have c := (install a).record (Rise.input (install a) (program a Q)) ⟪tag a,g,r⟫
  have d := Rise.other (program a Q) (install a).ltToken_def nz (by simp [Rise.key,pos])
  refine ⟨b.1.trans (c.1.trans (d.1.trans ?_)),fun j =>
    (b.2.1 j).mpr ((c.2.1 j).mpr ((d.2.1 j).mpr ?_)),fun j =>
      (b.2.2 j).trans ((c.2.2 j).trans ((d.2.2 j).trans ?_))⟩
  · simp [program,active,require,tail]
  · exact .inl (by simp [active])
  simp [program,active,give,tail]

theorem select_after (st : Rise.Stable a) (loc : Local a.rest) (hs : (trials a).Open ∅)
    {g : M} (ready : ∀ p ∈ g, (requests a Q).chosen (trials a) ∅ p) (r : M) :
    ∃ j, (requests a Q).chosen (trials a) ∅ (mark a r j) := by
  obtain ⟨need,eligible,out⟩ := request a Q st.decl g r
  have all : ∀ p ∈ (requests a Q).need ⟪1,tag a,g,r⟫, (requests a Q).chosen (trials a) ∅ p := by
    rw [need]
    intro p hp
    rcases mem_bitInsert_iff.mp hp with rfl | old
    · exact Rise.start (install a) (program a Q) (stable a st) hs
    exact ready _ old
  obtain ⟨j,_,ans⟩ := (requests a Q).record (trials a) hs all (by
    intro u op inc
    refine ⟨u,eligible u,?_⟩
    rw [out]
    apply Prepares.extend _ op
    apply prepare_mark a st loc (i := 0) (inc _ (by rw [need]; simp)) le_rfl r
    simp)
  rw [out] at ans
  exact ⟨j,ans _ (by simp)⟩

theorem support {r j : M} (sel : (requests a Q).chosen (trials a) ∅ (mark a r j)) :
    ((requests a Q).plan (trials a)).Supports ∅ (fun w => Past w r j) :=
  Plan.supports_of_token sel fun w h => (marked a w r j).mp h

theorem unique (hs : (trials a).Open ∅) {r s j : M}
    (first : (requests a Q).chosen (trials a) ∅ (mark a r j))
    (second : (requests a Q).chosen (trials a) ∅ (mark a s j)) : r = s := by
  obtain ⟨_,⟨_,_,u,_⟩,_,_,v,_⟩ := ((support a Q first).and (support a Q second)).realize hs
  simpa only [pi₁_pair] using congrArg pi₁ (u.symm.trans v)

theorem select (st : Rise.Stable a) (loc : Local a.rest) (c : M↓[ℒₒᵣ] ⊧ OneColumn.C) (r : M) :
    ∃ j, (requests a Q).chosen (trials a) ∅ (mark a r j) ∧
      ((requests a Q).plan (trials a)).Supports ∅ (fun w => Past w r j) := by
  have hs : (trials a).Open ∅ := (Ground.open_iff n _ _).mpr c
  obtain ⟨j,chosen⟩ := select_after a Q st loc hs (g := ∅) (by simp) r
  exact ⟨j,chosen,support a Q chosen⟩

/-- Even a nonstandard list of request codes can be given fixed
record slots and one common internal guard. -/
theorem select_below (st : Rise.Stable a) (loc : Local a.rest) (c : M↓[ℒₒᵣ] ⊧ OneColumn.C)
    (b : M) : ∃ A, (∀ r < b, (requests a Q).chosen (trials a) ∅ (mark a r (zget A r))) ∧
      ((requests a Q).plan (trials a)).Supports ∅ (fun w => ∀ r < b, Past w r (zget A r)) := by
  have := ((requests a Q).plan (trials a)).selected_def ∅
  have := mark_def a
  have d : ℒₒᵣ-relation[M] (fun r j =>
      (requests a Q).chosen (trials a) ∅ (mark a r j)) := by
    apply DefinablePred.comp (P := ((requests a Q).plan (trials a)).selected ∅)
    apply DefinableFunction₂.comp (F := mark a) <;> infer_instance
  obtain ⟨A,hA⟩ := Code.Internal.array_choice d (fun r (_ : r < b) => by
    obtain ⟨j,hj,_⟩ := select a Q st loc c r
    exact ⟨j,hj⟩)
  have df : ℒₒᵣ-function₁[M] (fun r => mark a r (zget A r)) := by
    apply DefinableFunction₂.comp (F := mark a)
    · infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  obtain ⟨g,mem⟩ := finite_range df b
  refine ⟨A,hA,g,?_,0,0,?_⟩
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := (mem p).mp hp
    exact hA r hr
  intro w _ fit r hr
  exact (marked a w r _).mp (fit _ ((mem _).mpr ⟨r,hr,rfl⟩))

end Cardinals.Triples.Selection.Bounded.Store.RecordStore
end
