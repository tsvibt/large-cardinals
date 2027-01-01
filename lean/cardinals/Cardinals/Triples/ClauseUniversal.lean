module

public import Cardinals.Triples.ClauseEnclose

/-!
# A record of truth contains every old name and is transitive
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
variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m a}
    {P : V → Prop}
theorem zero_below (pos : 0 < a) : Below a 0 := fun i => (get_le 0 i).trans_lt pos

def trivialArgs (pos : 0 < a) : Args V a 0 where
  refs _ := 0
  bound _ i _ := zero_below pos i

theorem Realized.universal (pos : 0 < a)
    (real : Realized R ar N D (save C qqVerum (trivialArgs pos)) P)
    (root : Rooted C) (room : probesFit N) (sat : Compositional N P)
    (bd : qqVerum+(0+1+1) ≤ N) (j t : V) :
    (j < a → interp P 1 j a) ∧ (interp P 1 j t → interp P 1 t a → interp P 1 j a) := by
  let l := j+1+(t+1)
  let s := a+1+l
  have hj : j < s := (lt_add_one j).trans_le (le_self_add.trans le_add_self)
  have ht : t < s := (lt_add_one t).trans_le (le_add_self.trans le_add_self)
  have ha : a < s := (lt_add_one a).trans_le le_self_add
  obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real l 0 0
  have view : Seen P N s D b F₀ := eq
  have ent : Entry M D m qqVerum (trivialArgs pos) F₀ := run.seen.2.2
  have zero := root M D b F₀ run.seen.2.1
  obtain ⟨Z,front,_⟩ := path.split_at (read_blocks M.h 0)
  obtain ⟨U,first,second⟩ := front.split_add
  have law := ledger_read M run.ledger (lt_add_one m) first second
  rw [ent.formula,ent.depth,ent.out] at law
  have ok := (run.ledger m (lt_add_one m)).1
  rw [ent.depth] at ok
  have al : Aligned D 0 0 F₀.names (tupleOf F₀.entries m) := ⟨ok.1.1,ent.params⟩
  have read (k : V) (hk : k < s) :
      interp P 1 k a ↔ ¬leq M.w (boundary (zget F₀.names a)) (π₁ (zget F₀.names k)) := by
    have ans := view.record run room law first zero hk ha ⟨bd,by simp⟩
      (zero_below (pos.trans ha)) al
    exact ans.trans (and_iff_left (sat.booleans.top _ _ bd))
  constructor
  · intro small
    rw [read j hj,← ent.out]
    exact ent.range j small
  intro jt ta
  have low := (read t ht).mp ta
  have le := view.downward run room zero hj ht jt
  have bc := ((raw M).ordered.coherent M.t law.1).1
  exact (read j hj).mpr fun bad => low ((M.t.2.2.2 _ bc _ (top_mem M (run.names j hj).1)
    _ (top_mem M (run.names t ht).1)).2 bad le)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
