module

public import Cardinals.Triples.OnePairReading

/-!
# Storing a test in a bit

A header at the query time is the extension of a header at the
earlier six-point prefix. On literal record headers extension leaves
the earlier data alone. The proof only needs the abstract slot laws.
Take the test to be existence of a double reading, or the command
excluding simultaneous rejections, at a strict cell.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.OnePair
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s A T W D h i r a : V}
    {t : Valid q g e s} {b x y : Labels s}
    {L : Slots t b} {P : RankTest L r}

/-- Use i = 5 for the six coordinates. The existential on u allows
the source to have its own admission threshold, encoded in L.valid.
There is no well-founded recursion on the bit being defined. -/
def Stored (P : RankTest L r) (i A : V) (x : Labels s) (a : V) : Prop :=
  ∃ (w : Action t b) (U u : V), t.table.Fix w.fn (point t A 0) ∧
    w.Sends i A U ∧ Column t i U ∧ t.table.lt (point t U i) x ∧
    L.valid (point t U 0) u ∧ a = L.extend (point t U 0) x u ∧ P.holds U u

namespace Stored

theorem grow (st : Stored P i A x a) (vx : x ≠ t.table.e)
    (le : t.table.le x y) (vy : y ≠ t.table.e) :
    Stored P i A y (L.extend x y a) := by
  obtain ⟨w,U,u,fw,move,col,lt,hu,rfl,d⟩ := st
  have ux := t.table.le_trans (col.mono zero_le le_rfl) (t.table.le_of_lt lt)
  exact ⟨w,U,u,fw,move,col,t.table.lt_of_lt_of_le lt le,hu,
    L.extend_push (.unit t b) hu (by simpa using ux) vx le vy,d⟩

theorem image (st : Stored P i A x a) (ir : r ≤ i)
    (ba : t.table.lt b (point t A 0)) (vx : x ≠ t.table.e)
    (f : Action t b) (moved : f.Sends i A D)
    (le : t.table.le (f.fn x) y) (vy : y ≠ t.table.e) :
    Stored P i D y (L.push f x y a) := by
  obtain ⟨w,U,u,fw,move,col,lt,hu,rfl,d⟩ := st
  obtain ⟨j,fj,law⟩ := lift_word f w ba fw
  have cap := f.map.strict lt (t.table.tie_ne_of_le le vy)
  obtain ⟨X,live,send⟩ := f.image col (t.table.ne_of_lt cap)
  have bound := t.table.lt_of_le_of_lt (send i le_rfl).2
    (t.table.lt_of_lt_of_le cap le)
  have fx := (send 0 zero_le).1
  have now := P.image (col.truncate ir) (live.truncate ir) hu f (send.mono ir) d
  refine ⟨j,X,_,fj.mono (moved 0 zero_le).2,?_,live,bound,
    L.push_valid f hu fx live.start,?_,now⟩
  · intro k ki
    have eq := j.map.tie (t.table.tie_symm (moved k ki))
    rw [law] at eq
    exact t.table.tie_trans eq (t.table.tie_trans (f.map.tie (move k ki)) (send k ki))
  have ux := t.table.le_trans (col.mono zero_le le_rfl) (t.table.le_of_lt lt)
  have xy := t.table.le_trans (live.mono zero_le le_rfl) (t.table.le_of_lt bound)
  rw [L.push_extend f hu ux vx le vy,L.extend_push f hu fx live.start xy vy]

/-- A positive test on the eligible prefix is stored one edge later. -/
theorem next (ba : t.table.lt b (point t A 0))
    (eligible : Position t A T i (i+1)) (hi : i ≤ h)
    (step : Edge t h T W) (ha : L.valid (point t T 0) a) (yes : P.holds T a) :
    Stored P i A (point t W 0) (L.extend (point t T 0) (point t W 0) a) := by
  obtain ⟨_,_,v,fix,send,_⟩ := eligible
  exact ⟨.of_fix v fix ba,T,a,fix,send,step.source.truncate hi,
    step.sep hi zero_le,ha,rfl,yes⟩

/-- At an earlier stored prefix, the action supplied by eligibility
can be rolled back to unchanged header data. The hypothesis only
asks for that implication on a header whose extension is a. -/
def Rolls (P : RankTest L r) (A T a : V) :=
  ∀ ⦃U X u⦄, Column t r U → Column t r X → L.valid (point t U 0) u →
    a = L.extend (point t U 0) (point t T 0) u →
    ∀ f : Action t b, t.table.Fix f.fn (point t A 0) → f.Sends r U X →
    P.holds X (L.push f (point t U 0) (point t X 0) u) →
    P.holds X (L.extend (point t U 0) (point t X 0) u)

/-- Stored evidence precludes rejection right now. This only needs
the current prefix through i+1 and an earlier prefix through i. -/
theorem conflict (st : Stored P i A (point t T 0) a) (ir : r+1 ≤ i)
    (ba : t.table.lt b (point t A 0)) (col : Column t (i+1) T)
    (eligible : Position t A T i (i+1)) (roll : Rolls P A T a) :
    ¬ P.K.holds T a := by
  intro no
  obtain ⟨w,U,u,fw,move,src,lt,hu,eq,d⟩ := st
  obtain ⟨_,_,v,fix,toT,cap⟩ := eligible
  let f : Action t b := .of_fix v fix ba
  have sent : f.Sends i A T := toT
  have endLive : f.fn (point t T 0) ≠ t.table.e :=
    t.table.tie_ne_of_le (t.table.le_trans (f.map.le
      (col.mono zero_le (lt_add_one i).le)) cap) col.visible
  obtain ⟨X,dst,fx⟩ := f.image src (t.table.ne_of_lt (f.map.strict lt endLive))
  obtain ⟨j,fj,law⟩ := lift_word f w ba fw
  have send : j.Sends i T X := by
    intro k ki
    have same := j.map.tie (t.table.tie_symm (sent k ki))
    rw [law] at same
    exact t.table.tie_trans same (t.table.tie_trans (f.map.tie (move k ki)) (fx k ki))
  have ri := (lt_add_one r).le.trans ir
  have pos := P.image (src.truncate ri) (dst.truncate ri) hu f (fx.mono ri) d
  have old := roll (src.truncate ri) (dst.truncate ri) hu eq f fix (fx.mono ri) pos
  have ut := t.table.le_trans (src.mono zero_le le_rfl) (t.table.le_of_lt lt)
  have jt := (send 0 zero_le).1
  have tx := t.table.le_trans (j.grows _) jt
  apply no
  refine ⟨j,X,0,dst.truncate ir,send.mono ir,?_⟩
  change P.holds X (L.push j (point t T 0) (point t X 0) a)
  rw [eq,L.push_fixed j (L.extend_valid hu ut col.start)
    (fj.mono (sent 0 zero_le).2) jt dst.start]
  have comp : L.extend (point t T 0) (point t X 0)
      (L.extend (point t U 0) (point t T 0) u) =
      L.extend (point t U 0) (point t X 0) u :=
    L.extend_push (.unit t b) hu (by simpa using ut) col.start tx dst.start
  rwa [comp]

end Stored
end Cardinals.Triples.Code.Internal.OnePair
end