module

public import Cardinals.Triples.PhysicalRows
public import Cardinals.Triples.PhysicalCellMarker

/-!
# A directed system of eligible cells from one column

The same selected condition supplies the positive slots, numerical
order and searches. Only the choice of positive row names within
each slot and the interpretation of their readings remain parameters
of the raw label construction.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    (a : Numeric.Extension n) (Q : Requests M)

def selected (i : M) := ∃ r, chosen a Q (RecordStore.mark a r i)

theorem selected_def : ℒₒᵣ-predicate (selected a Q) := by
  have := ((requests a Q).plan (trials a)).selected_def ∅
  have := RecordStore.mark_def a
  apply Definable.exs
  apply DefinablePred.comp (P := ((requests a Q).plan (trials a)).selected ∅)
  apply DefinableFunction₂.comp (F := RecordStore.mark a) <;> infer_instance

theorem placed {i : M} (sel : selected a Q i) :
    ((requests a Q).plan (trials a)).Supports ∅ (fun w => placement w (saved w i)) := by
  obtain ⟨r,h⟩ := sel
  refine ⟨insert (RecordStore.mark a r i) ∅,?_,5+1,0,?_⟩
  · intro p hp
    simp only [mem_bitInsert_iff] at hp
    rcases hp with rfl | bad
    · exact h
    simp at bad
  intro w room fit
  exact of_past (n := n) (l := 0) room ((marked a w r i).mp (fit _ (by simp))).1

def slots (st : Rise.Stable a) (loc : RecordStore.Local a.rest) (hs : (trials a).Open ∅) :
    Slots (install a) (RecordStore.program a Q) where
  named := selected a Q
  defined := selected_def a Q
  start := by
    obtain ⟨i,h⟩ := start a Q st loc hs
    exact ⟨i,_,h⟩
  placed _ h := placed a Q h
  above := by
    rintro i j ⟨r,hi⟩ ⟨s,hj⟩
    obtain ⟨k,hk⟩ := common a Q st loc hs hi hj
    refine ⟨k,⟨_,hk⟩,Plan.supports_of_token hk ?_⟩
    intro w sat
    have up := ((marked a w ⟪0,insert i (insert j ∅)⟫ k).mp sat).2
    exact ⟨up i (by simp),up j (by simp)⟩

def cells (n : M) (c : M↓[ℒₒᵣ] ⊧ OneColumn.C) :
    Slots (install (Rise.pureNumbers n)) (RecordStore.program (Rise.pureNumbers n) Q) :=
  slots _ Q (Rise.stable_pure n) (fun _ _ _ _ _ h => h) ((Ground.open_iff n _ _).mpr c)

theorem directed (n : M) (c : M↓[ℒₒᵣ] ⊧ OneColumn.C) :
    let d := cells Q n c
    (∀ i, ¬d.lt i i) ∧ (∀ i j, ∃ k, d.lt i k ∧ d.lt j k) :=
  ⟨(cells Q n c).irrefl ((Ground.open_iff n _ _).mpr c),(cells Q n c).upper⟩

end Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
end
