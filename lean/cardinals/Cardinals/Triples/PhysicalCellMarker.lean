module

public import Cardinals.Triples.PhysicalCellStore
public import Cardinals.Triples.RecordStoreRequest

/-!
# Selecting a common upper cell

Reuse the record request with parameter ⟪r,names⟫. The marker checks
the saved past together with one strict comparison for every slot in
names. In particular, the same new index works at all heights and
lengths. Its two columns can vary between trials.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
open Language RecordStore

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
  {w v n g i j names : M}

def bounds (w p : M) :=
  ∀ k ∈ π₂ (π₁ (π₂ p)), below w (saved w k) (saved w (π₂ (π₂ p)))

theorem bounds_def : ℒₒᵣ-relation[M] bounds := by
  have := below_def (M := M)
  have := saved_def (M := M)
  unfold bounds
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableRel₃.comp (P := below)
  · infer_instance
  · apply DefinableFunction₂.comp (F := saved) <;> infer_instance
  apply DefinableFunction₂.comp (F := saved)
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

theorem bounds_local : Store.Local (M := M) bounds := by
  intro w v p eq _ h k hk
  rw [← below_core,← saved_core v,← saved_core v,← eq,below_core,saved_core,saved_core]
  exact h k hk

theorem bounds_records : RecordStore.Local (M := M) bounds := by
  intro w v p ch old h k hk
  have km : k ≤ p := (lt_of_mem hk).le.trans ((pi₂_le_self _).trans
    ((pi₁_le_self _).trans (pi₂_le_self _)))
  rw [below_change ch,saved,saved,old k km,old _ ((pi₂_le_self _).trans (pi₂_le_self _))]
  exact h k hk

theorem bounds_move (step : Guard.Advance w v) (p : M) (h : bounds w p) : bounds v p := by
  intro k hk
  rw [below_advance step,saved_advance step,saved_advance step]
  exact h k hk

variable (a : Numeric.Extension n)

def check (w p : M) := RecordStore.check a w p ∧ (π₁ p = tag a → bounds w p)

theorem check_def : ℒₒᵣ-relation (check a) := by
  have := RecordStore.check_def a
  have := bounds_def (M := M)
  unfold check
  definability

def install : Numeric.Extension n :=
  { a with
    rest := check a
    restDef := check_def a
    locality := fun w v p eq old h =>
      ⟨RecordStore.check_local a w v p eq old h.1,fun e => bounds_local w v p eq old (h.2 e)⟩ }

theorem stable (st : Rise.Stable a) : Rise.Stable (install a) where
  decl := st.decl
  live := st.live
  move step p h := ⟨(RecordStore.stable a st).move step p h.1,fun e => bounds_move step p (h.2 e)⟩

theorem records (loc : RecordStore.Local a.rest) : RecordStore.Local (install a).rest :=
  fun w v p ch old h => ⟨RecordStore.records a loc w v p ch old h.1,
    fun e => bounds_records w v p ch old (h.2 e)⟩

abbrev trials := (install a).backend.trials

theorem marked (w r j : M) :
    (trials a).sat w (mark a r j) ↔
      Past w r j ∧ ∀ k ∈ π₂ r, below w (saved w k) (saved w j) := by
  change (install a).backend.dispatch w _ ↔ _
  rw [(install a).unchanged (by simp [mark,install,tag_numeric])]
  rw [(install a).toBackend.dispatch_other (by simp [mark,install,tag_decl])
    (fun b => by simp [mark,install,tag_search])]
  change check a w (mark a r j) ↔ _
  simp [check,RecordStore.check,mark,RecordStore.test,bounds]

theorem prepare_mark (st : Rise.Stable a) (loc : RecordStore.Local a.rest)
    (mem : ⟪a.tags.decl,i⟫ ∈ g) (late : g ≤ j) (r : M)
    (old : ∀ k ∈ names, ∃ x, mark a x k ∈ g) :
    Prepares (trials a) g (insert (mark a ⟪r,names⟫ j) ∅) := by
  apply prepare (stable a st) (records a loc) mem late ⟪r,names⟫ names
  · intro k hk
    obtain ⟨x,hx⟩ := old k hk
    exact ((le_pair_right x k).trans (le_pair_right _ _)).trans_lt ((lt_of_mem hx).trans_le late)
  · intro w hr fit k hk
    obtain ⟨x,hx⟩ := old k hk
    exact (of_past hr ((marked a w x k).mp (fit _ hx)).1).1
  intro z _ past _ high
  apply (trials a).fits_insert.mpr
  exact ⟨(marked a _ _ _).mpr ⟨past,by rwa [pi₂_pair]⟩,by simp [Trials.fits]⟩

variable (Q : Requests M)

abbrev requests := Rise.requests (install a) (RecordStore.program a Q)
abbrev chosen := (requests a Q).chosen (trials a) ∅

theorem select_after (st : Rise.Stable a) (loc : RecordStore.Local a.rest)
    (hs : (trials a).Open ∅) (ready : ∀ p ∈ g, chosen a Q p)
    (old : ∀ k ∈ names, ∃ x, mark a x k ∈ g) (r : M) :
    ∃ j, chosen a Q (mark a ⟪r,names⟫ j) := by
  obtain ⟨need,eligible,out⟩ := RecordStore.request a Q st.decl g ⟪r,names⟫
  have same : RecordStore.requests a Q = requests a Q := rfl
  rw [same] at need eligible out
  have all : ∀ p ∈ (requests a Q).need ⟪1,tag a,g,⟪r,names⟫⟫, chosen a Q p := by
    rw [need]
    intro p hp
    rcases mem_bitInsert_iff.mp hp with rfl | h
    · exact Rise.start (install a) (RecordStore.program a Q) (stable a st) hs
    exact ready _ h
  obtain ⟨j,_,ans⟩ := (requests a Q).record (trials a) hs all (by
    intro u op inc
    refine ⟨u,eligible u,?_⟩
    rw [out]
    apply Prepares.extend _ op
    apply prepare_mark a st loc (i := 0) (inc _ (by rw [need]; simp)) le_rfl r
    intro k hk
    obtain ⟨x,hx⟩ := old k hk
    exact ⟨x,inc _ (by rw [need]; exact mem_bitInsert_iff.mpr (.inr hx))⟩)
  rw [out] at ans
  exact ⟨j,ans _ (by simp)⟩

theorem start (st : Rise.Stable a) (loc : RecordStore.Local a.rest) (hs : (trials a).Open ∅) :
    ∃ k, chosen a Q (mark a ⟪0,∅⟫ k) :=
  select_after a Q st loc hs (g := ∅) (by simp) (by simp) 0

theorem common (st : Rise.Stable a) (loc : RecordStore.Local a.rest)
    (hs : (trials a).Open ∅) {r s i j : M}
    (left : chosen a Q (mark a r i)) (right : chosen a Q (mark a s j)) :
    ∃ k, chosen a Q (mark a ⟪0,insert i (insert j ∅)⟫ k) := by
  apply select_after a Q st loc hs (g := insert (mark a r i) (insert (mark a s j) ∅))
  · intro p hp
    simp only [mem_bitInsert_iff] at hp
    rcases hp with rfl | rfl | bad
    · exact left
    · exact right
    simp at bad
  intro k hk
  simp only [mem_bitInsert_iff] at hk
  rcases hk with rfl | rfl | bad
  · exact ⟨r,by simp⟩
  · exact ⟨s,by simp⟩
  simp at bad

end Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
end
