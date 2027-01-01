module

public import Cardinals.Triples.PhysicalCellStore
public import Cardinals.Triples.RiseLabels

/-!
# Directed cell order in the selected history

A positive index is a selected slot. Its value on a trial is a
boundary and a six-entry column. Order is strict separation on a
support. The two comparisons used in transitivity can have different
supports. Add a separate least cell for the numerical names.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    {a : Numeric.Extension n} {Q : Requests M}

structure Slots (a : Numeric.Extension n) (Q : Requests M) where
  named : M → Prop
  defined : ℒₒᵣ-predicate named
  start : ∃ k, named k
  placed : ∀ i, named i → ((Rise.requests a Q).plan a.backend.trials).Supports ∅
    (fun w => placement w (saved w i))
  above : ∀ i j, named i → named j → ∃ k, named k ∧
    ((Rise.requests a Q).plan a.backend.trials).Supports ∅
      (fun w => below w (saved w i) (saved w k) ∧ below w (saved w j) (saved w k))

namespace Slots
variable (d : Slots a Q)

abbrev Index := Option {i // d.named i}

def lt : d.Index → d.Index → Prop
  | _, none => False
  | none, some _ => True
  | some i, some j => ((Rise.requests a Q).plan a.backend.trials).Supports ∅
      (fun w => below w (saved w i.val) (saved w j.val))

theorem least (i : d.Index) : ¬d.lt i none := by cases i <;> simp [lt]

theorem positive (i : d.Index) : d.lt none i ↔ i ≠ none := by cases i <;> simp [lt]

theorem upper (i j : d.Index) : ∃ k, d.lt i k ∧ d.lt j k := by
  obtain ⟨b,hb⟩ := d.start
  let x := i.getD ⟨b,hb⟩
  let y := j.getD ⟨b,hb⟩
  obtain ⟨k,hk,h⟩ := d.above x.val y.val x.property y.property
  refine ⟨some ⟨k,hk⟩,?_,?_⟩
  · cases i with
    | none => trivial
    | some i => exact h.imp (fun _ ok => ok.1)
  cases j with
  | none => trivial
  | some j => exact h.imp (fun _ ok => ok.2)

private theorem room : ((Rise.requests a Q).plan a.backend.trials).Supports ∅
    (fun w => Ground.Room n 0 0 w) := ⟨∅,by simp,0,0,fun _ hw _ => hw⟩

theorem trans {i j k : d.Index} (ij : d.lt i j) (jk : d.lt j k) : d.lt i k := by
  cases k with
  | none => exact (d.least _ jk).elim
  | some k =>
    cases i with
    | none => trivial
    | some i =>
      cases j with
      | none => exact (d.least _ ij).elim
      | some j =>
        unfold lt at ij jk ⊢
        exact (((room (a := a) (Q := Q)).and (d.placed j j.property)).and
          (ij.and jk)).imp fun _ h => PhysicalCell.trans h.1.1 h.1.2.1 h.2.1 h.2.2

theorem irrefl (hs : a.backend.trials.Open ∅) (i : d.Index) : ¬d.lt i i := by
  cases i with
  | none => exact d.least _
  | some i =>
    intro bad
    obtain ⟨_,⟨hr,p⟩,b⟩ := (((room (a := a) (Q := Q)).and (d.placed i i.property)).and bad).realize hs
    exact PhysicalCell.irrefl hr p.1 b

end Slots
end Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
end
