module

public import Cardinals.Triples.SelectExtend
public import Cardinals.Triples.ClauseDelivery

/-!
# Reading all members of the new record, including names added later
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {P : V → Prop}
variable {C : Condition V m s}

def RangeRow (P : V → Prop) (t d r : V) :=
  interp P 0 r d ∧ ∀ y, interp P 0 y t → interp P 1 y r

theorem Realized.range_row {hi : i < s} {hj : j < s}
    (real : Realized R ar N D (added N v C (lt_add_one s).le (rangeCondition m hi hj)) P)
    (root : Rooted C) (fwd : Forward R) (room : probesFit N) (bd : qqVerum+(0+1+1) ≤ N) :
    RangeRow P i j s := by
  suffices all : ∀ y, interp P 0 s j ∧ (interp P 0 y i → interp P 1 y s) from
    ⟨(all 0).1,fun y => (all y).2⟩
  intro y
  let t := s+1+(y+1)
  have hs : s < t := (lt_add_one _).trans_le le_self_add
  have hy : y < t := (lt_add_one _).trans_le le_add_self
  obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real (y+1) 0 0
  have view : Seen P N t D b F₀ := eq
  obtain ⟨vi,_,encl,inside',q,held⟩ := run.seen.2.2
  constructor
  · apply (view.inside run fwd room hs (hj.trans hs)).mpr
    exact .inr (by rw [pi₁_pair,pi₂_pair]; exact inside')
  intro hit
  have old := (view.inside run fwd room hy (hi.trans hs)).mp hit
  obtain ⟨Z,front,_⟩ := path.split_at (read_blocks M.h 0)
  obtain ⟨U,first,second⟩ := front.split_add
  have law := record_read M held.2.2 held.1.1 held.2.1.1 front.source U Z first second
  have vy := (run.names y hy).1
  have low := Window.in_range M vy vi.1 held.2.1.1 law.2.2.2.1 encl old
  have hz := root M D b F₀ run.seen.2.1.1
  apply (view.delivery run room law first hz hy hs low).1
  have fit : fitsAt N qqVerum (0+1+1) := ⟨bd,by simp⟩
  obtain ⟨fitB,high,_⟩ := limits run fit
  have valid : Accepts M.L (width D (0+1+1)) (point M.t F₀.col 0)
      ⟪⟪q,zget F₀.names 0⟫,zget F₀.names y⟫ := by
    rw [width_next,width_next,accepts_next,pi₁_pair,pi₂_pair,accepts_next,pi₁_pair,pi₂_pair]
    exact ⟨⟨held.1.1,hz.1⟩,vy⟩
  simpa only [bit,appendPair,pi₁_pair,pi₂_pair] using
    (recipes run).verum fitB (run.av.edge.target.truncate high.le) valid

theorem Realized.temporary_range (real : Realized R ar N D (cutCondition s) P)
    (size : Enough D N) (fwd : Forward R) (room : probesFit N) (bd : qqVerum+(0+1+1) ≤ N)
    (hi : i < s+1+1+1+l) (old : interp P 0 i (s+1)) :
    ∃ Q : V → Prop, Compositional N Q ∧ RangeRow Q i (s+1+1) (s+1+1+1+l) ∧
      ∀ z, Tokens.Legal N (s+1+1+1+l) z → (P z ↔ Q z) := by
  let t := s+1+1+1+l
  have hj : s+1+1 < t := (lt_add_one _).trans_le le_self_add
  let tc := cutTest R ar N D s
  obtain ⟨v,_,agree⟩ := real.active tc size l
  have op := real.range_open fwd room bd hi hj old agree
  have check : Test R ar N D (fixedCuts s l) := tc.more le_self_add
  have test := ((check.locked v).more (lt_add_one t).le).both (rangeTest ar N D 0 hi hj)
  obtain ⟨w,act⟩ := start_active test size op
  have same := added_coherent act.2.2.1
  obtain ⟨Q,real',sat,read⟩ := act.complete_model (zero_le.trans_lt (lt_add_one _)) room
  have root : Rooted (fixedCuts s l) := fun _ _ _ _ h => h.1 0 zero_le
  refine ⟨Q,sat,real'.range_row root fwd room bd,?_⟩
  intro z legal
  have larger : Tokens.Legal N (t+1) z :=
    ⟨legal.1,legal.2.1,fun j => (legal.2.2 j).trans (lt_add_one t)⟩
  exact (agree z legal).trans (((same z legal).1.trans (same_sat legal larger w 0)).trans
    (read z larger).symm)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
