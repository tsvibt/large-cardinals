module

public import Cardinals.Triples.SelectAbove
public import Cardinals.Triples.PowerInner

/-!
# Three membership steps between old names give room for a copy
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

variable {P : V → Prop} {A : Trial V} {F₀ : Page V} {C : Condition V m s}
    {ar : ℒₒᵣ-relation[V] Wire.rel}

/-- Covering every numeral rules out the numerical case of the E atom. -/
def HighRow (P : V → Prop) (y : V) := interp P 1 0 y ∧ ¬ Tagged P y

theorem Realized.high_row (real : Realized Wire.rel ar N D C P)
    (root : Rooted C) (sat : Compositional N P) (room : probesFit N)
    (bd : hopCode+(0+1+1) ≤ N) (all : ∀ i, Tagged P i → interp P 1 i y) :
    HighRow P y := by
  refine ⟨all 0 (real.wired_zero root sat bd),fun h => ?_⟩
  have self := all _ h
  obtain ⟨x,hop⟩ := h
  let l := x+1+(y+1)
  have hx : x < s+l := (lt_add_one _).trans_le (le_self_add.trans le_add_self)
  have hy : y < s+l := (lt_add_one _).trans_le (le_add_self.trans le_add_self)
  obtain ⟨M,b,F,W,run,_,_,eq⟩ := real l 0 0
  have view : Seen P N (s+l) D b F := eq
  obtain ⟨k,_,num⟩ := view.hop_read run room hx hy hop
  have lt := ((view.wired_below run room hy hy num).mp self).2
  rw [num.2.2.2] at lt
  exact _root_.lt_irrefl _ lt

theorem Seen.off_base (view : Seen P N s D b F₀)
    (run : Realizes Wire.rel N (restrict Wire.rel ar N D C) A D b F₀)
    (path : Chain A.t A.h (blocks A.h (0+1+1)) F₀.col W)
    (sat : Compositional N P) (bd : hopCode+(0+1+1) ≤ N) (hy : y < s)
    (h : ¬ Tagged P y) : π₁ (zget F₀.names y) ≠ base A.w := by
  intro bot
  have num : A.Number F₀.col (LabelsPA.fieldAt (zget F₀.names y) 5) (zget F₀.names y) :=
    ⟨(run.names y hy).1,(run.names y hy).2,bot,rfl⟩
  exact h ((sat.hop_meaning bd _).mp (view.wired_successor run path bd hy num))

theorem Seen.edge_under (view : Seen P N s D b F₀)
    (run : Realizes Wire.rel N C A D b F₀) (room : probesFit N)
    (hx : x < s) (hy : y < s) (pos : π₁ (zget F₀.names y) ≠ base A.w)
    (mem : interp P 1 x y) : under A.w (zget F₀.names x) (zget F₀.names y) := by
  let u := zget F₀.names x
  let v := zget F₀.names y
  have hit : A.other.pos.holds F₀.col ⟪u,v⟫ := by
    simpa [rawAtom,dispatch,Tuples.side] using
      (view.read_pair run room (binary_rel (.inr rfl)) hx hy).mp mem
  rcases hit with ⟨bot,_⟩ | ⟨_,z,_,read⟩
  · exact (pos (by simpa only [pi₂_pair] using bot)).elim
  have ans : Answer A.w v 2 ⟪coord A.t F₀.col 1,coord A.t F₀.col (1+1),z,u⟫ := by
    change Answer A.w (π₁ (Cell.atZero ⟪u,v⟫ z)) 2
      ⟪coord A.t F₀.col 1,coord A.t F₀.col (1+1),π₁ (π₂ (Cell.atZero ⟪u,v⟫ z)),
        π₂ (π₂ (Cell.atZero ⟪u,v⟫ z))⟫ at read
    simpa only [Cell.atZero,pi₁_pair,pi₂_pair] using read
  rcases ans with ⟨_,bad⟩ | ⟨out,_⟩
  · exact (ne_of_lt Syntax.lt2 bad).elim
  simp only [Outside,pi₁_pair,pi₂_pair] at out
  exact fun yes => out (.inr yes)

theorem Seen.high_top (view : Seen P N s D b F₀)
    (run : Realizes Wire.rel N C A D b F₀) (room : probesFit N)
    (zero : A.Number F₀.col 0 (zget F₀.names 0)) (hy : y < s)
    (pos : π₁ (zget F₀.names y) ≠ base A.w) (mem : interp P 1 0 y) :
    ¬leq A.w (π₁ (zget F₀.names y)) (base A.w) := by
  have ok := (run.names y hy).1
  have low := view.edge_under run room (zero_le.trans_lt hy) hy pos mem
  unfold under at low
  rw [zero.2.2.1] at low
  intro bad
  have h := ((raw A).ordered.coherent A.t ok).1
  have hb := (point A.t A.B A.H).property
  rw [A.hb] at hb
  exact low ((A.t.2.2.2 _ h _ (top_mem A ok) _ hb).2 ((raw A).upward A.t ok).1 bad)

structure Steps (P : V → Prop) (x u v y : V) : Prop where
  first : interp P 1 x u
  second : interp P 1 u v
  third : interp P 1 v y
  h₁ : HighRow P u
  h₂ : HighRow P v
  h₃ : HighRow P y

theorem Seen.steps_gap (view : Seen P N s D b F₀)
    (run : Realizes Wire.rel N (restrict Wire.rel ar N D C) A D b F₀)
    (zero : A.Number F₀.col 0 (zget F₀.names 0))
    (path : Chain A.t A.h (blocks A.h (0+1+1)) F₀.col W)
    (sat : Compositional N P) (room : probesFit N) (bd : hopCode+(0+1+1) ≤ N)
    (hx : x < s) (hu : u < s) (hv : v < s) (hy : y < s) (h : Steps P x u v y) :
    Gap A F₀.col (zget F₀.names x) (zget F₀.names y) := by
  have pu := view.off_base run path sat bd hu h.h₁.2
  have pv := view.off_base run path sat bd hv h.h₂.2
  have py := view.off_base run path sat bd hy h.h₃.2
  exact ⟨_,_,run.names _ hu,run.names _ hv,
    view.high_top run room zero hu pu h.h₁.1,view.high_top run room zero hv pv h.h₂.1,
    view.edge_under run room hx hu pu h.first,view.edge_under run room hu hv pv h.second,
    view.edge_under run room hv hy py h.third⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
