module

public import Cardinals.Triples.WireCode
public import Cardinals.Triples.PowerBST
public import Cardinals.Triples.CapHop

/-!
# Separating tagged data from successor on the same trial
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

theorem Seen.wired_below (view : Seen P N s D b F₀)
    (run : Realizes Wire.rel N C A D b F₀) (room : probesFit N)
    (hi : i < s) (hx : x < s) (h : A.Number F₀.col k (zget F₀.names x)) :
    interp P 1 i x ↔ π₁ (zget F₀.names i) = base A.w ∧ LabelsPA.fieldAt (zget F₀.names i) 5 < k := by
  have low : π₁ (π₂ ⟪zget F₀.names i,zget F₀.names x⟫) = base A.w := by
    rw [pi₂_pair]; exact h.2.2.1
  have num := (Cell.numerical A.t 5 A.B A.H A.hb (plain V) A.h (S := F₀.col) low).1
  simpa [rawAtom,dispatch,Tuples.side,Cell.smaller,h.2.2.2] using
    (view.read_pair run room (binary_rel (.inr rfl)) hi hx).trans
      (show rawAtom A F₀ 1 i x ↔ Cell.smaller A.w ⟪zget F₀.names i,zget F₀.names x⟫ by
        simpa [rawAtom,dispatch,Tuples.side] using num)


theorem Wire.has_forward : Forward (Wire.rel (V := V)) := by
  have lt : (0:V)+1 < Wire.code 0 0 := by
    unfold Wire.code Wire.block
    rw [zero_add]
    exact lt_of_le_of_lt le_add_self (lt_add_one _)
  exact ⟨0+1,Wire.code 0 0,lt,.inr ⟨lt,.inl ⟨0,0,rfl,rfl⟩⟩⟩

theorem Seen.hop_read (view : Seen P N s D b F₀)
    (run : Realizes Wire.rel N C A D b F₀) (room : probesFit N)
    (hx : x < s) (hy : y < s) (h : Hop P x y) :
    ∃ k, A.Number F₀.col (k+1) (zget F₀.names x) ∧ A.Number F₀.col k (zget F₀.names y) := by
  have first : firstSigns A = Window.signs A := by
    unfold firstSigns
    apply ite_eq_left
    rw [run.rel]
    exact Wire.has_forward
  apply (Window.hop_iff A run.rel (run.names x hx) (run.names y hy)).mp
  constructor
  · change (Window.signs A).pos.holds F₀.col ⟪zget F₀.names x,zget F₀.names y⟫
    simpa [rawAtom,dispatch,Tuples.side,first] using
      (view.read_pair run room (binary_rel (.inl rfl)) hx hy).mp h.1
  simpa [rawAtom,dispatch,Tuples.side] using
    (view.read_pair run room (binary_rel (.inr rfl)) hy hx).mp h.2

theorem conj_hit {ar : ℒₒᵣ-relation[V] Wire.rel}
    (run : Realizes Wire.rel N (restrict Wire.rel ar N D C) A D b F₀)
    (fit : fitsAt N (qqAnd u v) n)
    (hu : IsSemiformula ℒₛₑₜ n u) (hv : IsSemiformula ℒₛₑₜ n v)
    (ok : Accepts A.L (width D n) (point A.t F₀.col 0) q)
    (left : bitAt b (slot 0) ⟪u,n,F₀.col,q⟫)
    (right : bitAt b (slot 0) ⟪v,n,F₀.col,q⟫) :
    bitAt b (slot 0) ⟪qqAnd u v,n,F₀.col,q⟫ := by
  have op : BinaryOp 0 (qqAnd u v) u v := .inl ⟨rfl,rfl⟩
  obtain ⟨fitB,high,_⟩ := limits run fit
  obtain ⟨Y,Z,ru,rv,l,r,_,_,out⟩ := (recipes run).binary fitB
    (op.block fitB) (slot_tags 0) op.lt.1 op.lt.2 hu hv
  have rh := (lt_add_one (allow b (qqAnd u v))).trans ((lt_add_one _).trans high)
  have col := run.av.edge.target
  have valid : (par A D n).valid (point A.t F₀.col 0) q := ok
  apply (gives_bit out.1 col high.le valid).mpr
  apply cannot_reject_twice (col.truncate rh.le) valid
  exact ⟨(gives_bit l.1 col (ru.trans rh.le) valid).mp left,
    (gives_bit r.1 col (rv.trans rh.le) valid).mp right⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
