module

public import Cardinals.Triples.PhysicalSelection

/-!
# The two lower arguments of a physical record

For qualified codes the supported ternary relation is exactly the
unguarded reading restricted to the two lower cells. This reduces a
record on the quotient to its behavior on qualified, lower arguments.
The support of the answer can depend on these later arguments.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.PhysicalCell.Reading
open Language Classical

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    {a : Numeric.Extension n} {Q : Requests M}
    (r : Reading M) (d : Slots a Q) (hs : a.backend.trials.Open ∅)
    {x y z : M}

theorem guard (hx : r.qual d x) (hy : r.qual d y) (lt : d.lt (cell d y) (cell d x)) :
    ((Rise.requests a Q).plan a.backend.trials).Supports ∅
      (fun w => π₁ (Rise.arg w x) = 1 ∧ lower w (Rise.arg w y) (Rise.arg w x)) := by
  rcases hx with b | ⟨tag,name,_⟩
  · rw [show cell d x = none by simp [cell,b.1]] at lt
    exact (d.least _ lt).elim
  rcases hy with b | ⟨t,m,_⟩
  · exact ⟨∅,by simp,0,0,fun _ _ _ => by simp [lower,Rise.arg,b.1,tag]⟩
  unfold cell at lt
  rw [dite_eq_left (show π₁ x = 1 ∧ d.named (slot x) from ⟨tag,name⟩),
    dite_eq_left ⟨t,m⟩] at lt
  unfold Slots.lt at lt
  exact lt.imp fun w h => by simpa [Rise.arg,lower,t,tag] using h

def supported (x y z : M) := ((Rise.requests a Q).plan a.backend.trials).Supports ∅
  (fun w => r.read w (Rise.arg w x) (Rise.arg w y) (Rise.arg w z))

theorem rel_iff (hx : r.qual d x) (hy : r.qual d y) (hz : r.qual d z) :
    (r.raw d hs).rel x y z ↔ d.lt (cell d y) (cell d x) ∧
      d.lt (cell d z) (cell d x) ∧ r.supported (a := a) (Q := Q) x y z := by
  constructor
  · intro h
    exact ⟨r.left_low d hs hx hy h,(r.raw d hs).low _ _ _ hx hy hz h,
      h.imp (fun _ t => t.2.2.2)⟩
  rintro ⟨l,m,h⟩
  exact (((r.guard d hx hy l).and (r.guard d hx hz m)).and h).imp
    fun _ t => ⟨t.1.1.1,t.1.1.2,t.1.2.2,t.2⟩

theorem records (o : a.backend.Order (a.requests (Rise.input a Q)) ∅)
    (P : ((r.raw d hs).data o).Label → ((r.raw d hs).data o).Label → Prop)
    (hx : r.qual d x)
    (exactOn : ∀ y z, r.qual d y → r.qual d z →
      d.lt (cell d y) (cell d x) → d.lt (cell d z) (cell d x) →
      (r.supported (a := a) (Q := Q) x y z ↔
        P ((r.raw d hs).label o y) ((r.raw d hs).label o z))) :
    ((r.raw d hs).data o).QRecords d.lt (cell d x) P := by
  let f := r.raw d hs
  apply ((f.data o).records_iff _ _ _).mp
  refine ⟨⟨x,hx⟩,rfl,?_⟩
  rintro ⟨y,hy⟩ ⟨z,hz⟩
  refine (r.rel_iff d hs hx hy hz).trans ?_
  apply and_congr_right
  intro left
  apply and_congr_right
  intro right
  have e := exactOn y z hy hz left right
  rw [f.label_mk o hy, f.label_mk o hz] at e
  exact e

end Cardinals.Triples.Selection.Bounded.Store.PhysicalCell.Reading
end
