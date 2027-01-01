module

public import Cardinals.Triples.NumPrevious
public import Cardinals.Triples.PowerOrdinal

/-!
# A selected number with a member has a selected predecessor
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





variable {P : V → Prop} {C : Condition V m s}
    {ar : ℒₒᵣ-relation[V] Wire.rel}

/-- The value of x may vary from trial to trial. One literal member
forces it to be positive on the trial used for the reversed test. -/
theorem Realized.previous (real : Realized Wire.rel ar N D C P)
    (sat : Compositional N P) (room : probesFit N)
    (bd : prevCode+(0+1+1) ≤ N) (num : Tagged P x) (h : interp P 1 i x) :
    HasPrev P x := by
  obtain ⟨y,step⟩ := num
  let l := x+1+(y+1)+(i+1)
  have hx : x < s+l := (lt_add_one _).trans_le (le_self_add.trans (le_self_add.trans le_add_self))
  have hy : y < s+l := (lt_add_one _).trans_le (le_add_self.trans (le_self_add.trans le_add_self))
  have hi : i < s+l := (lt_add_one _).trans_le (le_add_self.trans le_add_self)
  obtain ⟨A,b,F₀,W,run,_,path,eq⟩ := real l 0 0
  have view : Seen P N (s+l) D b F₀ := eq
  obtain ⟨k,_,nx⟩ := view.hop_read run room hy hx step
  have pos : 0 < k := zero_le.trans_lt (((view.wired_below run room hi hx nx).mp h).2)
  rcases zero_or_succ k with rfl | ⟨k,rfl⟩
  · exact (_root_.lt_irrefl _ pos).elim
  have now : Present A.t A.H A.B (coord A.t F₀.col 0) (k+1) := by
    have iff := Ground.exact_domain A.t A.hb A.H A.B
      (Cell.policy A.t 5 A.B A.H A.hb (plain V) A.h) (point A.t F₀.col 0).property (n := k+1)
    exact iff.mpr ⟨_,⟨nx.1,nx.2.2⟩,fun _ v =>
      Ground.unique A.t A.hb A.H A.B _ v ⟨nx.1,nx.2.2⟩⟩
  obtain ⟨u,nu⟩ := A.number now (lt_add_one k).le
  exact (sat.prev_meaning bd x).mp (view.prev_at run path bd hx nx nu)



end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
