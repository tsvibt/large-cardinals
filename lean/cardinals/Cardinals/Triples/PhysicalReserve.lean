module

public import Cardinals.Triples.PhysicalSelection

/-!
# One upper cell for a whole internal initial segment

Collect a bound on the chosen markers for selected slots below b.
Use a single request for a fresh upper cell above all of them. Its
index can be fixed before the arithmetic diagram, height and length
of the common trial are specified.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
open Language IsMapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    (a : Numeric.Extension n) (Q : Requests M)

def Reserve (b k w : M) :=
  placement w (saved w k) ∧ ∀ i < b, selected a Q i →
    placement w (saved w i) ∧ below w (saved w i) (saved w k)

theorem reserve (st : Rise.Stable a) (loc : RecordStore.Local a.rest)
    (hs : (trials a).Open ∅) (b : M) :
    ∃ k, b ≤ k ∧ selected a Q k ∧
      ((requests a Q).plan (trials a)).Supports ∅ (Reserve a Q b k) := by
  have alg := ((requests a Q).plan (trials a)).selected_def ∅
  have := selected_def a Q
  have := RecordStore.mark_def a
  have dp : ℒₒᵣ-relation[M] (fun i r => selected a Q i → chosen a Q (RecordStore.mark a r i)) := by
    apply Definable.imp
    · apply DefinablePred.comp (P := selected a Q); infer_instance
    apply DefinablePred.comp (P := ((requests a Q).plan (trials a)).selected ∅)
    apply DefinableFunction₂.comp (F := RecordStore.mark a) <;> infer_instance
  obtain ⟨d,bound⟩ := bounded_image dp b (fun i _ => by
    by_cases h : selected a Q i
    · obtain ⟨r,hr⟩ := h
      exact ⟨r,fun _ => hr⟩
    exact ⟨0,fun e => (h e).elim⟩)
  obtain ⟨names,listed⟩ := finite_part (selected_def a Q) b
  obtain ⟨g,mem⟩ := finite_part alg (RecordStore.mark a d b + 1)
  have old (i) (hi : i ∈ names) : ∃ r, RecordStore.mark a r i ∈ g := by
    obtain ⟨small,sel⟩ := (listed i).mp hi
    obtain ⟨r,rd,h⟩ := bound _ small
    exact ⟨r,(mem _).mpr ⟨le_iff_lt_succ.mp (pair_le_pair le_rfl
      (pair_le_pair rd.le small.le)),h sel⟩⟩
  obtain ⟨k,hk⟩ := select_after a Q st loc hs (fun p hp => ((mem p).mp hp).2) old 0
  have support : ((requests a Q).plan (trials a)).Supports ∅
      (fun w => Ground.Room n (5+1) 0 w ∧ Reserve a Q b k w) := by
    refine ⟨insert (RecordStore.mark a ⟪0,names⟫ k) g,?_,5+1,0,?_⟩
    · intro p hp
      rcases mem_bitInsert_iff.mp hp with rfl | prev
      · exact hk
      exact ((mem p).mp prev).2
    intro w room fit
    have hr : Ground.Room n (5+1) 0 w := room
    have info := (marked a w ⟪0,names⟫ k).mp (fit _ (by simp))
    refine ⟨hr,of_past hr info.1,fun i hi sel => ?_⟩
    have inside := (listed i).mpr ⟨hi,sel⟩
    obtain ⟨r,u⟩ := old i inside
    have past := ((marked a w r i).mp (fit _ (mem_bitInsert_iff.mpr (.inr u)))).1
    exact ⟨of_past hr past,info.2 i (by simpa using inside)⟩
  have chosenK : selected a Q k := ⟨_,hk⟩
  refine ⟨k,le_of_not_gt ?_,chosenK,support.imp fun _ h => h.2⟩
  intro lt
  obtain ⟨w,room,ok,up⟩ := support.realize hs
  exact irrefl room ok.1 (up k lt chosenK).2

/-- One common realization with the order, the numerical reserves, the
diagram and any other supported predicate, all for the same history. -/
theorem simultaneous (st : Rise.Stable a) (loc : RecordStore.Local a.rest)
    (c : M↓[ℒₒᵣ] ⊧ OneColumn.C) (b m : M) :
    let A := install a
    let P := RecordStore.program a Q
    ∃ k arr, b ≤ k ∧ selected a Q k ∧
      (∀ i < m, Rise.named A P ∅ (zget arr i) ∧
        ((requests a Q).plan (trials a)).ReadsAs ∅ value i (zget arr i)) ∧
      ∀ {φ : M → Prop}, ((requests a Q).plan (trials a)).Supports ∅ φ →
        ∀ u h l t : M, ∃ w, Ground.Room n h l w ∧ Guard.paired (core w) ∧
          Reserve a Q b k w ∧ φ w ∧
          (∀ i < m, Guard.both (core w) i ∧ value w (zget arr i) = i) ∧
          Rise.Diagram A P u w ∧
          ∀ i ≤ u, Rise.named A P ∅ i → Guard.both (core w) (value w i + t) := by
  obtain ⟨k,high,sel,sup⟩ := reserve a Q st loc ((Ground.open_iff n _ _).mpr c) b
  obtain ⟨arr,decl,run⟩ := Rise.simultaneous_of_column (install a) (RecordStore.program a Q)
    (stable a st) c m
  refine ⟨k,arr,high,sel,decl,fun {_} hp u h l t => ?_⟩
  obtain ⟨w,room,pair,⟨⟨res,hit⟩,numbers,diag⟩,margin⟩ := run (sup.and hp) u h l t
  exact ⟨w,room,pair,res,hit,numbers,diag,margin⟩

end Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
end
