module

public import Cardinals.Triples.SignCompression

/-!
# A common proof for the two command signs

Apply Hu's rejection argument on available F columns. The matrix P
is the positive instance. N uses rejections of the negative children.
A current P gives its double rejection immediately. A current N is
handled by eliminating one child at a time.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.Signs
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s B H h i r m k T W a : V} {t : Valid q g e s}
    {L K : Slots t (point t B H)} {D X : RankTest L h}
    {A C : Signs L r} {P : RankTest L r} {N : RankTest L (r+1)}

/-- The first cost counts the edges before a negative matrix is
available. The second counts the edges needed to rule it out, given
that the positive matrix has already been ruled out locally. -/
structure Cross (D : RankTest L h) (P : RankTest L r)
    (N : RankTest L (r+1)) (m k : V) : Prop where
  advance : ∀ ⦃T W a⦄, Available t H h B T → Chain t h (m+1) T W →
    L.valid (point t T 0) a → D.holds T a → P.holds T a →
    N.holds W (L.extend (point t T 0) (point t W 0) a)
  exchange : ∀ X : RankTest L h, Stops (D.both X) P 0 → Stops (D.both X) N k

def wrap (P : RankTest L r) (N : RankTest L (r+1)) : Signs L (r+1+1) :=
  ⟨P.K.K,N.K⟩

/-- Two outer rejections. In the direct case keep N's denial while
abstracting P. In the dual case keep the rejection of P's double
rejection while abstracting N. -/
theorem Cross.safe (c : Cross D P N m k) (base : Column t H B)
    (high : r+1+1 < h) (budget : m+1 ≤ k) :
    Safe D (wrap P N) (k+1) := by
  have nh := (lt_add_one (r+1)).trans high
  have rh := (lt_add_one r).trans nh
  have top := lt_iff_succ_le.mp high
  constructor
  · have cl : Stops (D.both (N.K.raise high.le)) P (m+1) := by
      intro U Y u av path hu held hit
      have yes := c.advance av path hu held.1 hit
      have no := N.K.pass path.edge high.le av.start hu held.2
      have le := t.table.le_of_lt (path.edge.sep zero_le zero_le)
      exact N.conflict (path.target.truncate high.le)
        (L.extend_valid hu le path.target.start) no yes
    intro U Y u av path hu old both
    have one := (cl.weaken budget).force base rh av path hu ⟨old,both.2⟩
    have two := P.K.K.pass path.edge high.le av.start hu both.1
    have le := t.table.le_of_lt (path.edge.sep zero_le zero_le)
    exact P.K.conflict (path.target.truncate high.le)
      (L.extend_valid hu le path.target.start) two one
  have start : Stops (D.both (P.K.K.K.raise top)) P 0 := by
    intro U _ _ _ path hu held hit
    exact P.K.K.conflict (path.source.truncate top) hu held.2
      (OnePair.cannot_reject_twice (path.source.truncate rh.le) hu hit)
  intro U Y u av path hu old both
  have one := (c.exchange _ start).force base nh av path hu ⟨old,both.1⟩
  have two := N.K.K.pass path.edge top av.start hu both.2
  have le := t.table.le_of_lt (path.edge.sep zero_le zero_le)
  exact N.K.conflict (path.target.truncate top)
    (L.extend_valid hu le path.target.start) two one

theorem Cross.pair (p : Safe D A m) (q' : Safe D C m) (base : Column t H B)
    (rh : r < h) :
    Cross D (A.pos.both C.pos) (A.neg.K.both C.neg.K) m (0+1+m+1+m) := by
  constructor
  · intro U Y u av path hu old hit
    exact ⟨p.deny base rh av path hu old hit.1,q'.deny base rh av path hu old hit.2⟩
  intro R no
  have init : Stops (D.both (R.both (C.pos.raise rh.le))) A.pos 0 := by
    intro U Y u av path hu held left
    exact no av path hu ⟨held.1,held.2.1⟩ ⟨left,held.2.2⟩
  have one := p.replace base rh init
  have mid : Stops (D.both (R.both (A.neg.K.raise (lt_iff_succ_le.mp rh)))) C.pos
      (0+1+m) := by
    intro U Y u av path hu held right
    exact one av path hu ⟨held.1,held.2.1,right⟩ held.2.2
  have two := q'.replace base rh mid
  intro U Y u av path hu held both
  exact two av path hu ⟨held.1,held.2,both.1⟩ both.2

/-- Two substitutions of the rejection of the opposite sign and
one final compression. The result is 2m + 3. -/
def binary (m : V) := 0+1+m+1+m+1

theorem Safe.conj (p : Safe D A m) (q' : Safe D C m) (base : Column t H B)
    (high : r+1+1 < h) : Safe D (A.conj C) (binary m) := by
  have rh := (lt_add_one r).trans ((lt_add_one (r+1)).trans high)
  apply (Cross.pair p q' base rh).safe base high
  have x : m ≤ 0+1+m := by rw [add_comm]; exact le_self_add
  exact (add_le_add_left x 1).trans le_self_add

/-- The guard does not need to have a complementary sign. The
induction hypothesis is used only with the guard present. -/
theorem Cross.guarded {G : RankTest L r} (base : Column t H B) (rh : r < h)
    (p : Safe (D.both (G.raise rh.le)) A m) :
    Cross D (G.both A.pos) ((G.raise (lt_add_one r).le).both A.neg.K)
      m (0+1+m) := by
  constructor
  · intro U Y u av path hu old hit
    exact ⟨G.pass path.edge rh.le av.start hu hit.1,
      p.deny base rh av path hu ⟨old,hit.1⟩ hit.2⟩
  intro R no
  have init : Stops ((D.both (G.raise rh.le)).both R) A.pos 0 := by
    intro U Y u av path hu held yes
    exact no av path hu ⟨held.1.1,held.2⟩ ⟨held.1.2,yes⟩
  intro U Y u av path hu held both
  exact p.replace base rh init av path hu ⟨⟨held.1,both.1⟩,held.2⟩ both.2

def unary (m : V) := 0+1+m+1

theorem Safe.guarded {G : RankTest L r} (base : Column t H B) (high : r+1+1 < h)
    (p : Safe (D.both (G.raise ((lt_add_one r).le.trans
      ((lt_add_one (r+1)).le.trans high.le)))) A m) :
    Safe D (A.guarded G) (unary m) := by
  have rh := (lt_add_one r).trans ((lt_add_one (r+1)).trans high)
  apply (Cross.guarded base rh p).safe base high
  rw [zero_add,add_comm m]

end Cardinals.Triples.Code.Internal.Signs
end
