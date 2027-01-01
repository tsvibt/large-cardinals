module

public import Cardinals.Triples.PowerTower

/-!
# The inserted row is the intersection and lies in the original collector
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

variable {t : V}

theorem copy_below (hx : x < a) (hy : y < a) (ht : t < a) : Below a (copyArgs x y t) :=
  (((zero_below (zero_le.trans_lt hx)).cons hx).cons hy).cons ht

def meetArgs (hx : x < a) (hy : y < a) (ht : t < a) : Args V a (1+1+1) where
  refs _ := copyArgs x y t
  bound _ i _ := copy_below hx hy ht i

theorem Realized.intersection (hx : x < a) (hy : y < a) (ht : t < a)
    (real : Realized R ar N D (inside C meetCode (meetArgs hx hy ht) hx hy) P)
    (root : Rooted C) (room : probesFit N) (sat : Compositional N P)
    (bd : meetCode+(1+1+1+1+1) ≤ N) : Intersection P x t a := by
  intro j
  let r := a+1+(j+1)
  have hj : j < r := (lt_add_one j).trans_le le_add_self
  have ha : a < r := (lt_add_one a).trans_le le_self_add
  obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real (j+1) 0 0
  have view : Seen P N r D b F₀ := eq
  have ent : Between M D m meetCode (meetArgs hx hy ht) x y F₀ := run.seen.2.2
  have zero := root M D b F₀ run.seen.2.1
  obtain ⟨Z,front,_⟩ := path.split_at (read_blocks M.h 0)
  obtain ⟨U,first,second⟩ := front.split_add
  have law := ledger_read M run.ledger (lt_add_one m) first second
  rw [ent.formula,ent.depth,ent.out] at law
  have ok := (run.ledger m (lt_add_one m)).1
  rw [ent.depth] at ok
  have al : Aligned D (1+1+1) (copyArgs x y t) F₀.names (tupleOf F₀.entries m) :=
    ⟨ok.1.1,ent.params⟩
  have read := view.record run room law first zero hj ha ⟨bd,meet_sf⟩
    ((copy_below hx hy ht).enlarge ha.le) al
  have iff := sat.meet_iff bd x y t 0 j
  refine ⟨fun hit => iff.mp (read.mp hit).2,fun h => read.mpr ⟨?_,iff.mpr h⟩⟩
  have le := view.downward run room zero hj (hx.trans ha) h.1
  have bound := ent.low
  rw [ent.out] at bound
  have bc := ((raw M).ordered.coherent M.t law.1).1
  exact fun bad => bound ((M.t.2.2.2 _ bc _ (top_mem M (run.names j hj).1)
    _ (top_mem M (run.names x (hx.trans ha)).1)).2 bad le)

theorem Realized.in_collector (hx : x < a) (hy : y < a) (ht : t < a)
    (real : Realized R ar N D (inside C meetCode (meetArgs hx hy ht) hx hy) P)
    (root : Rooted C) (collector : CollectorAt C y) (room : probesFit N)
    (sat : Compositional N P) (top : qqVerum+(0+1+1) ≤ N) : interp P 1 a y := by
  have ha : a < a+1+0 := (lt_add_one a).trans_le le_self_add
  obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real 0 0 0
  have view : Seen P N (a+1+0) D b F₀ := eq
  have ent : Between M D m meetCode (meetArgs hx hy ht) x y F₀ := run.seen.2.2
  have zero := root M D b F₀ run.seen.2.1
  obtain ⟨i,hi,hp,old⟩ := collector M D b F₀ run.seen.2.1
  obtain ⟨Z,front,_⟩ := path.split_at (read_blocks M.h 0)
  obtain ⟨U,first,second⟩ := front.split_add
  have law := ledger_read M run.ledger (hi.trans (lt_add_one m)) first second
  rw [old.formula,old.depth,old.out] at law
  have ok := (run.ledger i (hi.trans (lt_add_one m))).1
  rw [old.depth] at ok
  have al : Aligned D 0 0 F₀.names (tupleOf F₀.entries i) := ⟨ok.1.1,old.params⟩
  have read := view.record run room law first zero ha (hy.trans ha) ⟨top,by simp⟩
    (zero_below (zero_le.trans_lt ha)) al
  have upper := ent.high
  rw [ent.out] at upper
  exact read.mpr ⟨upper,sat.booleans.top _ _ top⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
