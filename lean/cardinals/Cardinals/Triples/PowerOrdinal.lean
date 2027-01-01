module

public import Cardinals.Triples.PowerSerial

/-!
# Successor on numerical names induces von Neumann successor
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}
variable {A : Trial V} {F₀ : Page V} {P : V → Prop} {C : Condition V m s}
    {ar : ℒₒᵣ-relation[V] nextRel}

theorem Seen.below_num (view : Seen P N s D b F₀)
    (run : Realizes nextRel N C A D b F₀) (room : probesFit N)
    (hi : i < s) (hx : x < s) (h : A.Number F₀.col k (zget F₀.names x)) :
    interp P 1 i x ↔ π₁ (zget F₀.names i) = base A.w ∧ LabelsPA.fieldAt (zget F₀.names i) 5 < k := by
  have low : π₁ (π₂ ⟪zget F₀.names i,zget F₀.names x⟫) = base A.w := by
    rw [pi₂_pair]; exact h.2.2.1
  have num := (Cell.numerical A.t 5 A.B A.H A.hb (plain V) A.h (S := F₀.col) low).1
  simpa [rawAtom,dispatch,Tuples.side,Cell.smaller,h.2.2.2] using
    (view.read_pair run room (binary_rel (.inr rfl)) hi hx).trans
      (show rawAtom A F₀ 1 i x ↔ Cell.smaller A.w ⟪zget F₀.names i,zget F₀.names x⟫ by
        simpa [rawAtom,dispatch,Tuples.side] using num)

theorem Realized.ordinal_step (real : Realized nextRel ar N D C P)
    (room : probesFit N) (h : interp P 0 y x) :
    interp P 1 x y ∧ (∀ i, interp P 1 i x → interp P 1 i y) ∧
      ∀ i, interp P 1 i y → ¬interp P 1 i x → Profile.Twins (interp P 1) i x := by
  have aux (i j : V) : interp P 1 x y ∧ (interp P 1 i x → interp P 1 i y) ∧
      (interp P 1 i y → ¬interp P 1 i x → (interp P 1 j i ↔ interp P 1 j x)) := by
    let l := x+1+(y+1)+(i+1+(j+1))
    have hx : x < s+l := (lt_add_one _).trans_le (le_self_add.trans (le_self_add.trans le_add_self))
    have hy : y < s+l := (lt_add_one _).trans_le (le_add_self.trans (le_self_add.trans le_add_self))
    have hi : i < s+l := (lt_add_one _).trans_le (le_self_add.trans (le_add_self.trans le_add_self))
    have hj : j < s+l := (lt_add_one _).trans_le (le_add_self.trans (le_add_self.trans le_add_self))
    obtain ⟨M,b,F₀,W,run,_,_,eq⟩ := real l 0 0
    have view : Seen P N (s+l) D b F₀ := eq
    obtain ⟨k,ny,nx⟩ := view.next_read run room hy hx h
    rw [view.below_num run room hx hy ny,view.below_num run room hi hx nx,
      view.below_num run room hi hy ny]
    refine ⟨⟨nx.2.2.1,nx.2.2.2.trans_lt (lt_add_one _)⟩,
      fun e => ⟨e.1,e.2.trans (lt_add_one _)⟩,?_⟩
    rintro ⟨baseI,lt⟩ no
    have val := (lt_succ_iff_le.mp lt).eq_or_lt.resolve_right (fun l => no ⟨baseI,l⟩)
    have ni : M.Number F₀.col k (zget F₀.names i) :=
      ⟨(run.names i hi).1,(run.names i hi).2,baseI,val⟩
    exact (view.below_num run room hj hi ni).trans (view.below_num run room hj hx nx).symm
  exact ⟨(aux 0 0).1,fun i => (aux i 0).2.1,fun i h₁ h₂ j => (aux i j).2.2 h₁ h₂⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
