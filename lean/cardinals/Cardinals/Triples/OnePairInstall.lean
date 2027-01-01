module

public import Cardinals.Triples.OnePairBits

/-!
# Budget for the two commands needed for installation

The past and the qualification of old parameters must be retained in
one rank-h test H. It may not mention the newly quantified pair. All
costs are in the ambient arithmetic model.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.OnePair
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s T W U h i r m k a : V}
    {t : Valid q g e s} {b : Labels s}
    {L K : Slots t b} {H : RankTest L h} {P : RankTest L r}

def OpenStart (H : RankTest L h) :=
  ∀ ⦃T a⦄, Column t h T → L.valid (point t T 0) a → H.holds T a →
    t.table.lt b (point t T 0)

def Closes (H : RankTest L h) (P : RankTest L r) (m : V) :=
  ∀ ⦃T W a⦄, Chain t h m T W → L.valid (point t T 0) a → H.holds T a →
    P.holds T a → False

theorem deny_after (clash : Closes H P m) (rh : r < h)
    (path : Chain t h (m+1) T W) (start : t.table.lt b (point t T 0))
    (ha : L.valid (point t T 0) a) (old : H.holds T a) :
    P.K.holds W (L.extend (point t T 0) (point t W 0) a) := by
  intro bad
  obtain ⟨_,_,_,_,short,valid,saved,test⟩ :=
    Premises.Failure.on_chain (P := Premises.unbound P) H bad ha start path rh le_rfl old
  exact clash short valid saved test

def ClosesAt (H : RankTest L h) (S : RankTest (L.prod K) i)
    (P : RankTest (L.prod K) r) (m : V) :=
  ∀ ⦃T W a z⦄, Chain t h m T W → L.valid (point t T 0) a → H.holds T a →
    K.valid (point t T 0) z → S.holds T ⟪a,z⟫ → P.holds T ⟪a,z⟫ → False

variable {S : RankTest (L.prod K) i} {B D : RankTest (L.prod K) r}

theorem retain_pair (fail : ClosesAt H S B m) (ih : i ≤ h) :
    Closes ((H.left K).both (S.raise ih)) B m := by
  intro T W u path hu held hit
  change L.valid (point t T 0) (π₁ u) ∧ K.valid (point t T 0) (π₂ u) at hu
  change H.holds T (π₁ u) ∧ S.holds T u at held
  refine fail (a := π₁ u) (z := π₂ u) path hu.1 held.1 hu.2 ?_ ?_
  · rw [pair_unpair]
    exact held.2
  rwa [pair_unpair]

/-- Once both branches close on the same fresh pair, compress each
separately and use incompatibility of the two guarded rejections.
Finally abstract the pair, retaining only the old data. -/
theorem deny_pair (room : OpenStart H) (ih : i < h) (rh : r < h)
    (left : ClosesAt H S B k) (right : ClosesAt H S D k)
    (endgame : ∀ ⦃T W a z⦄, Chain t h m T W → L.valid (point t T 0) a →
      H.holds T a → K.valid (point t T 0) z → S.holds T ⟪a,z⟫ →
      B.K.holds T ⟪a,z⟫ → D.K.holds T ⟪a,z⟫ → False)
    (path : Chain t h (k+1+m+1) T W) (ha : L.valid (point t T 0) a) (old : H.holds T a) :
    (someArg S).K.holds W (L.extend (point t T 0) (point t W 0) a) := by
  refine deny_after ?_ ih path (room path.source ha old) ha old
  intro X Y p chain hp saved hit
  obtain ⟨z,hz,sat⟩ := hit
  obtain ⟨Z,front,tail⟩ := chain.split_add
  have start := room chain.source hp saved
  have valid := (L.prod_valid K _ p z).mpr ⟨hp,hz⟩
  have keep : ((H.left K).both (S.raise ih.le)).holds X ⟪p,z⟫ :=
    ⟨by simpa only [RankTest.left,pi₁_pair] using saved,sat⟩
  have no := deny_after (retain_pair left ih.le) rh front start valid keep
  have opp := deny_after (retain_pair right ih.le) rh front start valid keep
  have now := S.pass front.edge ih.le start valid sat
  rw [L.prod_extend] at no opp now
  have le := t.table.le_of_lt (front.edge.sep zero_le zero_le)
  exact endgame tail (L.extend_valid hp le tail.source.start)
    (H.pass front.edge le_rfl start hp saved) (K.extend_valid hz le tail.source.start)
    now no opp

variable {G R N : RankTest (L.prod K) i}

/-- G includes the range test and low qualification. The two
B/D premises correspond to the two possible guarded signs. -/
structure Costs (H : RankTest L h) (G R N : RankTest (L.prod K) i)
    (B D : RankTest (L.prod K) r) (m : V) : Prop where
  room : OpenStart H
  yes : ClosesAt H (G.both N) B (m+1)
  other : ClosesAt H (G.both R) D (m+1)
  first : ClosesAt H ((G.raise (lt_add_one i).le).both R.K) B (m+1)
  second : ClosesAt H ((G.raise (lt_add_one i).le).both N.K) D (m+1)
  both : ∀ ⦃T W a z⦄, Chain t h m T W → L.valid (point t T 0) a →
    H.holds T a → K.valid (point t T 0) z → G.holds T ⟪a,z⟫ →
    B.K.holds T ⟪a,z⟫ → D.K.holds T ⟪a,z⟫ → False

/-- The two commands are obtained simultaneously after 2m+3
edges, before spending the last edge on bit storage. -/
theorem commands (cost : Costs H G R N B D m) (ih : i+1 < h) (rh : r < h)
    (path : Chain t h (m+1+1+m+1) T W)
    (ha : L.valid (point t T 0) a) (old : H.holds T a) :
    (doubleRead G R N).K.holds W (L.extend (point t T 0) (point t W 0) a) ∧
    (doubleReject G R N).K.holds W (L.extend (point t T 0) (point t W 0) a) := by
  constructor
  · refine deny_pair (B := B) (D := D) (m := m) (k := m+1)
      (S := G.both (R.both N)) cost.room ((lt_add_one i).trans ih) rh ?_ ?_ ?_ path ha old
    · intro X Y p z chain hp past hz sat
      exact cost.yes chain hp past hz ⟨sat.1,sat.2.2⟩
    · intro X Y p z chain hp past hz sat
      exact cost.other chain hp past hz ⟨sat.1,sat.2.1⟩
    intro X Y p z chain hp past hz sat
    exact cost.both chain hp past hz sat.1
  refine deny_pair (B := B) (D := D) (m := m) (k := m+1)
    (S := (G.raise (lt_add_one i).le).both (R.K.both N.K))
    cost.room ih rh ?_ ?_ ?_ path ha old
  · intro X Y p z chain hp past hz sat
    exact cost.first chain hp past hz ⟨sat.1,sat.2.1⟩
  · intro X Y p z chain hp past hz sat
    exact cost.second chain hp past hz ⟨sat.1,sat.2.2⟩
  intro X Y p z chain hp past hz sat
  exact cost.both chain hp past hz sat.1

variable {j : V} {C : Comparison L}

/-- H must retain eligibility and enough data for local rollback.
The header comparison only sees a fixed boundary and inclusion of
both signs on all future inputs. -/
structure Prepared (H : RankTest L h) (d : Header L j)
    (G R N : RankTest (L.prod K) i) (C : Comparison L) : Prop where
  guard : G.Increasing (C.lift K)
  pos : R.Increasing (C.lift K)
  neg : N.Increasing (C.lift K)
  ready : ∀ ⦃X p⦄, Column t h X → L.valid (point t X 0) p → H.holds X p →
    Position t (d.spine p) X j (j+1) ∧ HeaderOrder C (d.spine p) X p

/-- Both bits are ready on the same header at the last time, after
2m+4 edges. For the record of the paper, i = 2 and j = 5. -/
theorem install (cost : Costs H G R N B D m) (d : Header L j)
    (prep : Prepared H d G R N C) (rh : r < h)
    (ij : i+1+1 ≤ j) (jh : j+1 ≤ h)
    (path : Chain t h (m+1+1+m+1+1) T W)
    (ha : L.valid (point t T 0) a) (old : H.holds T a) :
    (d.bit (doubleRead G R N) ((lt_add_one i).le.trans
      ((lt_add_one (i+1)).le.trans ij))).K.holds W
      (L.extend (point t T 0) (point t W 0) a) ∧
    (d.bit (doubleReject G R N).K ij).holds W
      (L.extend (point t T 0) (point t W 0) a) := by
  have low := (lt_add_one (i+1)).le.trans ij
  have high := lt_iff_succ_le.mpr jh
  have ih := lt_of_le_of_lt low high
  have ik := (lt_add_one i).le.trans low
  let bit := d.bit (doubleRead G R N) ik
  let saved := H.both ((doubleRead G R N).K.raise ih.le)
  have clash : Closes saved bit 0 := by
    intro X Y p ch hp good st
    obtain ⟨eligible,hdr⟩ := prep.ready ch.source hp good.1
    have inc := doubleRead_inc prep.guard prep.pos prep.neg
    have here : Stored (doubleRead G R N) j (d.spine p) (point t X 0) p := st
    exact here.conflict low (d.above hp) (ch.source.truncate jh) eligible
      (rolls_of_inc inc hdr) good.2
  obtain ⟨U,front,last⟩ := path.unsnoc
  obtain ⟨first,second⟩ := commands cost ih rh front ha old
  have tu := t.table.le_of_lt (front.edge.sep zero_le zero_le)
  have uw := t.table.le_of_lt (last.sep zero_le zero_le)
  have valid := L.extend_valid ha tu last.source.start
  have past := H.pass front.edge le_rfl (cost.room front.source ha old) ha old
  have eligible := (prep.ready last.source valid past).1
  have s₂ := d.write ij eligible last high.le valid second
  have single : Chain t h (0+1) U W := .cons last (.nil last.target)
  have s₁ := deny_after clash (lt_of_le_of_lt zero_le high) single
    (cost.room last.source valid past) valid ⟨past,first⟩
  have comp : L.extend (point t U 0) (point t W 0)
      (L.extend (point t T 0) (point t U 0) a) =
      L.extend (point t T 0) (point t W 0) a :=
    L.extend_push (.unit t b) ha (by simpa using tu) last.source.start uw last.target.start
  rw [comp] at s₁ s₂
  exact ⟨s₁,s₂⟩

end Cardinals.Triples.Code.Internal.OnePair
end
