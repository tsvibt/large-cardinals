module

public import Cardinals.Triples.InternalCommandsSigns
public import Cardinals.Triples.OnePairBits

/-!
# Sign conflicts on available columns

Based on the rejection and branching arguments of Boyang Hu, in particular
LTF/TOP3/Command.lean in Rogerhu12/laver-reflection. Here the two signs
can have a nonzero conflict cost. The base column and the availability
of the first column have to survive compression. See SIGN-BOUNDS.md.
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

/-- Retain D while testing P on the first column of an m-edge chain.
Only chains available from the given base are quantified over. -/
def Stops (D : RankTest L h) (P : RankTest L r) (m : V) : Prop :=
  ∀ ⦃T W a⦄, Available t H h B T → Chain t h m T W →
    L.valid (point t T 0) a → D.holds T a → P.holds T a → False

/-- The two claims needed by selection and by the one-pair record. -/
structure Safe (D : RankTest L h) (A : Signs L r) (m : V) : Prop where
  direct : Stops D (A.pos.both A.neg) m
  dual : Stops D (A.pos.K.both A.neg.K) m

theorem Stops.weaken (no : Stops D P m) (mk : m ≤ k) : Stops D P k := by
  intro U Y u av path hu old hit
  obtain ⟨_,first,_⟩ := path.split_at mk
  exact no av first hu old hit

theorem Safe.weaken (ok : Safe D A m) (mk : m ≤ k) : Safe D A k :=
  ⟨ok.direct.weaken mk,ok.dual.weaken mk⟩

theorem Safe.flip (ok : Safe D A m) : Safe D A.flip m :=
  ⟨fun _ _ _ av path hu old hit => ok.direct av path hu old ⟨hit.2,hit.1⟩,
   fun _ _ _ av path hu old hit => ok.dual av path hu old ⟨hit.2,hit.1⟩⟩

/-- An available version of the one-edge rejection rule. There is no
second pair of columns in this argument. -/
theorem Stops.force (no : Stops D P m) (base : Column t H B) (rh : r < h)
    (av : Available t H h B T) (path : Chain t h (m+1) T W)
    (ha : L.valid (point t T 0) a) (old : D.holds T a) :
    P.K.holds W (L.extend (point t T 0) (point t W 0) a) := by
  intro bad
  obtain ⟨U,front,last⟩ := path.unsnoc
  obtain ⟨f,_,live,hit⟩ := Premises.Failure.compress (P := Premises.unbound P)
    bad ha av.start path.edge last rh
  obtain ⟨S,_,short,sent,_⟩ := front.image f.allowed.1 live
  have active := av.image base f.allowed.1 f.fixed sent (by
    rw [← sent h le_rfl]
    exact short.source.visible)
  have move := f.sends_of_image sent
  exact no active short (L.push_valid f ha (move 0 zero_le).1 short.source.start)
    (D.image front.source short.source ha f move old)
    (hit S short.source move)

/-- A positive answer yields rejection of the opposite answer after m+1
edges. It need not give the rejection at the starting column. -/
theorem Safe.deny (ok : Safe D A m) (base : Column t H B) (rh : r < h)
    (av : Available t H h B T) (path : Chain t h (m+1) T W)
    (ha : L.valid (point t T 0) a) (old : D.holds T a) (yes : A.pos.holds T a) :
    A.neg.K.holds W (L.extend (point t T 0) (point t W 0) a) := by
  have cl : Stops (D.both (A.pos.raise rh.le)) A.neg m :=
    fun _ _ _ av' p v saved neg => ok.direct av' p v saved.1 ⟨saved.2,neg⟩
  exact cl.force base rh av path ha ⟨old,yes⟩

/-- Eliminate a split when one of the rejections is already present.
First force the other rejection, then spend m edges on their clash.
The extra test X can mention every parameter of the current assignment. -/
theorem Safe.replace (ok : Safe D A m) (base : Column t H B) (rh : r < h)
    (no : Stops (D.both X) A.pos k) :
    Stops (D.both X) A.neg.K (k+1+m) := by
  intro U W u av path hu held neg
  obtain ⟨Y,front,tail⟩ := path.split_add
  have high := lt_iff_succ_le.mp rh
  have left := no.force base rh av front hu held
  have right := A.neg.K.pass front.edge high av.start hu neg
  have le := t.table.le_of_lt (front.edge.sep zero_le zero_le)
  exact ok.dual (av.follow front) tail (L.extend_valid hu le front.target.start)
    (D.pass front.edge le_rfl av.start hu held.1) ⟨left,right⟩

/-- Padding the rank changes the horizon visible to a command.
Use one edge to convert both padded rejections back to the old rank. -/
theorem Safe.pad (ok : Safe D A m) (base : Column t H B) (ri : r ≤ i) (ih : i < h) :
    Safe D (A.raise ri) (0+1+m) := by
  have rh := lt_of_le_of_lt ri ih
  constructor
  · intro U W u av path hu old signs
    obtain ⟨_,first,_⟩ := path.split_at (show m ≤ 0+1+m by rw [add_comm]; exact le_self_add)
    exact ok.direct av first hu old signs
  intro U W u av path hu old bad
  obtain ⟨Y,front,tail⟩ := path.split_add
  have high := lt_iff_succ_le.mp ih
  have down (R : RankTest L r) (no : (R.raise ri).K.holds U u) :
      R.K.holds Y (L.extend (point t U 0) (point t Y 0) u) := by
    have cl : Stops ((R.raise ri).K.raise high) R 0 := by
      intro S _ _ _ p v held hit
      exact (R.raise ri).conflict (p.source.truncate high) v held hit
    exact cl.force base rh av front hu no
  have le := t.table.le_of_lt (front.edge.sep zero_le zero_le)
  exact ok.dual (av.follow front) tail (L.extend_valid hu le front.target.start)
    (D.pass front.edge le_rfl av.start hu old) ⟨down A.pos bad.1,down A.neg bad.2⟩

end Cardinals.Triples.Code.Internal.Signs
end
