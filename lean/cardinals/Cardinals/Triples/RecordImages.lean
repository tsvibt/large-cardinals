module

public import Cardinals.Triples.RecordPresent

/-!
# Storage commutes with the proposed action on headers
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
namespace Records
open OnePair
variable {w B H h k x y p u v a z S U f r : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w} {d : LabelsPA.Filter V}
namespace Plan
variable (M : Plan t k B H hb d h)

def Represents (x p a : V) := M.source.represents w x p a

theorem here (rep : M.Represents x p a) : M.Shows x p a := rep.1

theorem there (rep : M.Represents x p a) (l : Live w f x y) :
    M.Shows y (M.src.move f p) (jump w f x y a) := rep.2 f y l

theorem moved {X Y : Labels (carrier w)} (rep : M.Represents X p a) (j : Action t (point t B H))
    (le : t.table.le (j.fn X) Y) (vy : Y ≠ t.table.e) :
    M.Shows Y (M.dom.push j X Y p) ((Cell.domainAt t k B H hb d h).push j X Y a) :=
  M.there rep (live_of hb j le vy)

theorem one_at {X : Labels (carrier w)} (e : M.Shows X p a) :
    Flagged 0 a ↔ OnePair.Stored (doubleRead M.guard M.pos M.neg) k (M.head.spine p) X p :=
  (M.bit0 e).trans rawBit_iff

theorem two_at {X : Labels (carrier w)} (e : M.Shows X p a) :
    Flagged 1 a ↔ OnePair.Stored (doubleReject M.guard M.pos M.neg).K k (M.head.spine p) X p :=
  (M.bit1 e).trans rawBit_iff

theorem flags_move (ok : M.src.ok x p) (rep : M.Represents x p a)
    (l : Live w f x y) {i : V} (hi : i < 2) (bit : Flagged i a) :
    Flagged i (jump w f x y a) := by
  let X : Labels (carrier w) := ⟨x,(M.laws.legal ok).1⟩
  let Y : Labels (carrier w) := ⟨y,l.2.1⟩
  obtain ⟨j,rfl,le,vy⟩ := action (hb := hb) (X := X) (Y := Y) l
  have vx := t.table.tie_ne_of_le (t.table.le_trans (j.grows X) le) vy
  have now := M.here rep
  have next := M.there rep l
  have above := M.head.above (x := X) (a := p) ok
  have move := M.head.move (x := X) (y := Y) (a := p) ok j le vy
  have small : i ≤ 1 := lt_succ_iff_le.mp (by rwa [show (1 : V)+1 = 2 by norm_num])
  rcases small.eq_or_lt with rfl|lt
  · exact (M.two_at (X := Y) next).mpr
      (((M.two_at (X := X) now).mp bit).image M.mid above vx j move le vy)
  have eq : i = 0 := le_antisymm (lt_succ_iff_le.mp (by simpa using lt)) zero_le
  subst i
  exact (M.one_at (X := Y) next).mpr
    (((M.one_at (X := X) now).mp bit).image M.short above vx j move le vy)

theorem first_exact (rep : M.Represents (point t S 0) p a) :
    (Ground.low t hb H B d).holds S a ↔ M.first.K.holds S p ∧ M.second.holds S p := by
  have snd : Flagged 1 a ↔ M.second.holds S p := M.two_at (M.here rep)
  constructor
  · intro held
    refine ⟨?_,snd.mp held.2⟩
    rintro ⟨j,U,z,col,send,hit⟩
    apply held.1
    refine ⟨j,U,z,col,send,?_⟩
    exact (M.one_at (X := point t U 0) (M.moved rep j (send 0 zero_le).1 col.start)).mpr hit
  intro held
  refine ⟨?_,snd.mpr held.2⟩
  rintro ⟨j,U,z,col,send,hit⟩
  apply held.1
  refine ⟨j,U,z,col,send,?_⟩
  exact (M.one_at (X := point t U 0) (M.moved rep j (send 0 zero_le).1 col.start)).mp hit

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
