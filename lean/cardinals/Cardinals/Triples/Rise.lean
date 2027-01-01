module

public import Cardinals.Triples.RiseProgram
public import Cardinals.Triples.GuardRange
public import Cardinals.Triples.Numeric
public import Cardinals.Triples.BottomOrder

/-!
# No last selected number

Moving along the first edge of a reserved chain makes the successor
of each previously present number available. Request a larger name
and choose its slot before the height and length bounds are known.
The chosen value is allowed to vary across trials.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.Rise
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    (a : Numeric.Extension n) (Q : Requests M)

abbrev input := install Q a.ltToken a.ltToken_def
abbrev requests := a.full (input a Q)
abbrev named := a.bot (input a Q)

/-- This is a local transport condition on the residual instructions.
The numerical decisions and bounded searches are handled separately. -/
structure Stable (a : Numeric.Extension n) : Prop where
  decl : a.tags.decl = 0
  live : a.live = Guard.both
  move : ∀ {w v : M}, Guard.Advance w v → ∀ p, a.rest w p → a.rest v p

theorem initial_request (e : a.tags.decl = 0) :
    (requests a Q).need 0 = ∅ ∧ ∀ z, ¬(requests a Q).eligible 0 z := by
  have h := a.zero (input a Q) e
  rw [pair_zero] at h
  have g := Store.other a.tags (a.requests (input a Q)) (r := 0)
    (by simp [Tagged,pi₁_zero])
  obtain ⟨eq,no⟩ := initial Q a.ltToken_def
  exact ⟨g.1.trans (h.1.trans eq),fun z hz => no z ((h.2.1 z).mp ((g.2.1 z).mp hz))⟩

theorem larger_request (e : a.tags.decl = 0) (i : M) :
    (requests a Q).need ⟪1,0,i⟫ = insert ⟪a.tags.decl,i⟫ ∅ ∧
    (∀ z, (requests a Q).eligible ⟪1,0,i⟫ z) ∧
    ∀ z, (requests a Q).package ⟪1,0,i⟫ z =
      insert ⟪a.tags.decl,z⟫ (insert (a.ltToken i z) ∅) := by
  have sep (b : Bool) : 0 ≠ a.tags.search b := e ▸ a.tags.separate b
  have g := Store.other a.tags (a.requests (input a Q)) (r := ⟪1,0,i⟫)
    (by simp [Tagged,sep])
  have h := a.record (input a Q) ⟪0,i⟫
  obtain ⟨eq,ok,out⟩ := record Q a.ltToken_def i
  rw [e]
  exact ⟨g.1.trans (h.1.trans eq),fun z => (g.2.1 z).mpr ((h.2.1 z).mpr (ok z)),
    fun z => (g.2.2 z).trans ((h.2.2 z).trans (out z))⟩

theorem declaration (w i : M) : a.backend.trials.sat w ⟪a.tags.decl,i⟫ ↔
    a.live (core w) (value w i) := by
  change a.backend.dispatch w _ ↔ _
  simp [Backend.dispatch,Numeric.Extension.backend,declare]

theorem start (st : Stable a) (hs : a.backend.trials.Open ∅) :
    named a Q ∅ 0 := by
  obtain ⟨need,none⟩ := initial_request a Q st.decl
  change (requests a Q).chosen a.backend.trials ∅ ⟪a.tags.decl,0⟫
  rw [st.decl,pair_zero]
  apply first need none
  intro h l
  obtain ⟨w,r,_⟩ := hs (h+1) l
  obtain ⟨A,hA⟩ := Code.Internal.constant_array (0 : M) 1
  obtain ⟨v,room,paired,values,live⟩ := Guard.paired_seed r A 0
  refine ⟨v,room,a.backend.trials.fits_insert.mpr ⟨?_,by simp [Trials.fits]⟩⟩
  have ok := (declaration a v 0).mpr (by
    rw [st.live,values,hA 0 _root_.zero_lt_one]
    exact ⟨paired,live _ zero_le⟩)
  rwa [st.decl,pair_zero] at ok

/-- The bound g is the code of the whole current condition, so the
slot with index g is strictly above every old token code. -/
theorem extend (st : Stable a) {g i : M} (op : a.backend.trials.Open g)
    (mem : ⟪a.tags.decl,i⟫ ∈ g) :
    a.backend.trials.Open (g ∪ insert ⟪a.tags.decl,g⟫ (insert (a.ltToken i g) ∅)) := by
  have late := (le_pair_right _ _).trans_lt (lt_of_mem mem)
  intro h l
  obtain ⟨v,room,old,live⟩ := Guard.reserve (b := a.backend) st.live
    (fun step q => a.keep (fun j => (step.values j).symm) (st.move step q)) op mem h l 1
  obtain ⟨z,rz,kept,ec,small,new⟩ :=
    preserve a.backend.dispatch_local room old le_rfl (value v i + 1)
  refine ⟨z,rz,fun p hp => ?_⟩
  rcases mem_cup_iff.mp hp with m | m
  · exact kept _ m
  rcases mem_bitInsert_iff.mp m with rfl | m
  · apply (declaration a _ _).mpr
    rw [st.live,← ec,new]
    exact live i mem
  rcases mem_bitInsert_iff.mp m with rfl | m
  · apply (a.lt_sat _ _ _).mpr
    rw [new,small i late]
    exact lt_add_one _
  simp at m

theorem above (st : Stable a) {u : M} (hs : a.backend.trials.Open u)
    (i : M) (hi : named a Q u i) :
    ∃ j, named a Q u j ∧ ((requests a Q).plan a.backend.trials).Supports u
      (fun w => value w i < value w j) := by
  obtain ⟨need,eligible,out⟩ := larger_request a Q st.decl i
  have ready : ∀ p ∈ (requests a Q).need ⟪1,0,i⟫, (requests a Q).chosen a.backend.trials u p := by
    rw [need]
    intro p hp
    rcases mem_bitInsert_iff.mp hp with rfl | m
    · exact hi
    simp at m
  obtain ⟨j,_,ans⟩ := (requests a Q).record a.backend.trials hs ready (by
    intro g op inc
    refine ⟨g,eligible g,?_⟩
    rw [out]
    exact extend a st op (inc _ (by rw [need]; simp)))
  rw [out] at ans
  have tok : (requests a Q).chosen a.backend.trials u (a.ltToken i j) := ans _ (by simp)
  exact ⟨j,ans ⟪a.tags.decl,j⟫ (by simp),Plan.supports_of_token tok fun w t => (a.lt_sat w i j).mp t⟩

theorem order (st : Stable a) (hs : a.backend.trials.Open ∅) :
    a.backend.Order (a.requests (input a Q)) ∅ where
  opened := hs
  start := ⟨0,start a Q st hs⟩
  above := above a Q st hs
  compare _ _ hi hj := (a.lt (input a Q) ∅ hi hj).supports_or hs

end Cardinals.Triples.Selection.Bounded.Store.Rise
end
