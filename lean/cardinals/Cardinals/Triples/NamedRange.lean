module

public import Cardinals.Triples.NamedDecide

/-!
# Bounding witness tops and preserving strict query range
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
namespace Named

variable {s P E G J I L M : V} {A : Trial V}

variable {g : Word A}

/-- A nonnumerical name need not have arisen from an installation.
Its qualification supplies a word from its stored spine to the query.
Extensivity bounds its top by coordinate five, not necessarily zero. -/
theorem top_fifth (av : Available A.t A.H A.h A.B T) (ok : usable A T a) :
    leq A.w (π₁ a) (coord A.t T 5) := by
  have rank := (lt_add_one (5 : V)).le.trans A.high
  have eligible : Cell.Eligible A.t 5 T a := ok.2.2
  rcases eligible with num | ⟨_,_,wit,_,same,_⟩
  · rw [num,← A.hb]
    exact (A.t.rep.le _ _).mpr (A.t.table.le_trans (A.t.table.le_of_lt av.start)
      (av.edge.target.mono zero_le rank))
  by_cases num : π₁ a = base A.w
  · rw [num,← A.hb]
    exact (A.t.rep.le _ _).mpr (A.t.table.le_trans (A.t.table.le_of_lt av.start)
      (av.edge.target.mono zero_le rank))
  have sh := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h ok.1 num
  let X := point A.t (Cell.spine a) 5
  let Y := point A.t T 5
  have le : leq A.w X Y :=
    (A.t.rep.le X Y).mpr (A.t.table.le_trans (extensive A.t wit X) (same 5 le_rfl).1)
  exact (A.t.2.2.2 _ (top_mem A ok.1) _ X.property _ Y.property).2 sh.2.2.2.1.1 le

theorem below_after (av : Available A.t A.H A.h A.B T) (edge : Edge A.t A.h T U)
    (ok : usable A T a) :
    ¬leq A.w (coord A.t U 0) (π₁ (passLabel A T U a)) := by
  have rank := (lt_add_one (5 : V)).le.trans A.high
  have next := send_usable A av edge ok
  let X := point A.t U 0
  let Y := point A.t T 5
  have le : leq A.w (π₁ (passLabel A T U a)) Y :=
    (A.t.2.2.2 _ (top_mem A next.1) _ (top_mem A ok.1) _ Y.property).2
      (top_pass A ok.1 edge).1 (top_fifth av ok)
  intro bad
  exact edge.sep rank zero_le ((A.t.rep.le X Y).mp
    ((A.t.2.2.2 _ X.property _ (top_mem A next.1) _ Y.property).2 bad le))

/-- The image of the old boundary is visible because it lies below
the top of the output, which itself has a qualified image. -/
theorem Move.lower (go : Move A T U g) (ha : usable A T a) (hu : usable A T u)
    (lo : ¬leq A.w (boundary a) (π₁ u)) :
    ¬leq A.w (boundary (A.L.push g (point A.t T 0) (point A.t U 0) a))
      (π₁ (A.L.push g (point A.t T 0) (point A.t U 0) u)) := by
  have left := (raw A).ordered.coherent A.t ha.1
  have ha' := go.label ha
  have hu' := go.label hu
  let X : Labels (carrier A.w) := ⟨boundary a,left.1⟩
  let Y : Labels (carrier A.w) := ⟨π₁ u,top_mem A hu.1⟩
  let a' := A.L.push g (point A.t T 0) (point A.t U 0) a
  let u' := A.L.push g (point A.t T 0) (point A.t U 0) u
  let X' : Labels (carrier A.w) := ⟨boundary a',((raw A).ordered.coherent A.t ha'.1).1⟩
  let Y' : Labels (carrier A.w) := ⟨π₁ u',top_mem A hu'.1⟩
  have live := live_of A.hb g go.le go.dst.edge.target.start
  have l : level A.w X' (zget (code A.w g.length g.code) X) := (left.2 _ _ live).1
  have r : level A.w Y' (zget (code A.w g.length g.code) Y) :=
    ((raw A).ordered.signed.stable A.t hu.1 _ _ live).1
  rw [eval_action g X] at l
  rw [eval_action g Y] at r
  have low : A.t.table.lt Y X := fun bad => lo ((A.t.rep.le X Y).mpr bad)
  have endLe : A.t.table.le X' (point A.t U 5) :=
    (A.t.rep.le X' (point A.t U 5)).mp
      ((A.t.2.2.2 _ X'.property _ (top_mem A ha'.1) _ (point A.t U 5).property).2
        ((raw A).upward A.t ha'.1).1 (top_fifth go.dst ha'))
  have vis := (go.dst.edge.target.truncate ((lt_add_one (5 : V)).le.trans A.high)).visible
  have strict := g.map.strict low (A.t.table.tie_ne_of_le
    (A.t.table.le_trans ((A.t.rep.le (g.fn X) X').mp l.2) endLe) vis)
  intro bad
  exact strict (A.t.table.le_trans ((A.t.rep.le (g.fn X) X').mp l.2)
    (A.t.table.le_trans ((A.t.rep.le X' Y').mp bad) ((A.t.rep.le Y' (g.fn Y)).mp r.1)))

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
