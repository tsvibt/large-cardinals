module

public import Cardinals.Triples.ArithMeta

/-!
# Exact answers, including nonnumerical arguments and all query coordinates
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
namespace ArithmeticRecord
open Records OnePair
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}
namespace Trial
variable (D : Trial V)

theorem outside (x p z : V) :
    ¬Outside D.w (D.layout.template x p) z ↔ D.lower p z := by
  rw [Outside,D.address]
  exact Iff.rfl

theorem truth_low (ok : Active D.t x p) (yes : D.truth z) : D.lower p z := by
  unfold lower
  rw [yes.1,yes.2.1]
  exact fun bad => bad.elim ok.1.1.2.2.1 ok.1.1.2.2.1

theorem answer (ok : Active D.t x p) (tag : i = 2 ∨ i = 3)
    (hr : r ∈ carrier D.w) (hs : s ∈ carrier D.w) (hz : D.K.valid x z) :
    Answer D.w (D.layout.template x p) i ⟪r,s,z⟫ ↔ D.side i z := by
  simp only [Answer,pi₂_pair,D.table,D.tagged tag]
  by_cases low : Outside D.w (D.layout.template x p) z
  · have no := mt (D.outside x p z).mpr (not_not.mpr low)
    have neg := mt (D.truth_low ok (z := z)) no
    simp [low,side,neg]
  have below := (D.outside x p z).mp low
  simp [low,hr,hs,hz,below]

theorem truth_push {X Y : Labels (carrier D.w)} (hz : D.K.valid X z)
    (j : Action D.t (point D.t D.B D.H)) (le : D.t.table.le (j.fn X) Y)
    (vis : Y ≠ D.t.table.e) :
    D.side i (D.K.push j X Y z) ↔ D.side i z := by
  have eq : D.truth (D.K.push j X Y z) ↔ D.truth z :=
    Cell.transport_arithmetic D.t 5 D.B D.H D.hb (plain V) D.h D.rel hz j le vis
  simp only [side,eq]

theorem send_hit (ok : Active D.t x p) (live : Live D.w f x y)
    (tag : i = 2 ∨ i = 3) (hit : ⟪i,r,s,u,v⟫ ∈ data (D.layout.template x p))
    {m n : V} (hm : m ∈ carrier D.w) (hn : n ∈ carrier D.w) :
    Answer D.w (D.layout.template y (move D.t f p)) i
      ⟪m,n,jump D.w f x y u,jump D.w f x y v⟫ := by
  rw [D.table,D.tagged tag] at hit
  let X : Labels (carrier D.w) := ⟨x,ok.1.1.1⟩
  let Y : Labels (carrier D.w) := ⟨y,live.2.1⟩
  obtain ⟨j,rfl,le,vis⟩ := Plan.action (hb := D.hb) (X := X) (Y := Y) live
  have next : Active D.t y (move D.t (code D.w j.length j.code) p) :=
    ⟨(ok.1.1.push D.hb live).2,live.2.2.1⟩
  have good : D.K.valid X ⟪u,v⟫ := hit.2.2.1
  have moved := D.K.push_valid j good le vis
  have yes := (D.truth_push (i := i) good j le vis).mpr hit.2.2.2.2
  have ans := (D.answer next tag hm hn moved).mpr yes
  have eq : D.K.push j X Y ⟪u,v⟫ = ⟪D.L.push j X Y u,D.L.push j X Y v⟫ :=
    Slots.prod_push D.L D.L j X Y u v
  rw [eq] at ans
  exact ans


end Trial

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
