module

public import Cardinals.Triples.SavedDecision

/-!
# Reading a signed test directly at the next observation column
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
namespace SavedRecord
open Records OnePair ArithmeticRecord
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A O W Z m n k : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}

section
variable {L K F : Slots t (point t B H)}
    {past : RankTest L h} {G R : RankTest (L.prod K) (1+1)}
    {Pos D : RankTest (L.prod K) r}

theorem delayed (rule : OnePair.Rule past G R Pos D F m) (start : OpenStart past)
    (path : Chain t h (m+1) T W) (tail : Chain t h (m+1) W Z)
    (ha : L.valid (point t T 0) a) (old : past.holds T a)
    (hz : K.valid (point t T 0) z) (gate : G.holds T ⟪a,z⟫) :
    let y := ⟪L.extend (point t T 0) (point t W 0) a,K.extend (point t T 0) (point t W 0) z⟫
    (Pos.holds T ⟪a,z⟫ → R.holds W y) ∧ (D.holds T ⟪a,z⟫ → ¬R.holds W y) := by
  constructor
  · intro positive
    obtain ⟨O,U,p,c,av,first,last,_,cut,hp,roll,_,qual,pos,_,_,hit⟩ :=
      rule.decode path ha old hz gate
    exact hit (OnePair.forward rule.ir rule.rh.le rule.base av first last cut hp hz roll rule.tr
      rule.up rule.no qual (pos positive) path)
  intro negative read
  have base := start path.source ha old
  have le := t.table.le_of_lt (path.edge.sep zero_le zero_le)
  have valid := (L.prod_valid K _ _ _).mpr ⟨ha,hz⟩
  have pass := past.pass path.edge le_rfl base ha old
  have ok := G.pass path.edge (rule.ir.trans rule.rh.le) base valid gate
  have no := D.pass path.edge rule.rh.le base valid negative
  rw [Slots.prod_extend] at ok no
  exact rule.backward_clash tail (L.extend_valid ha le path.target.start) pass
    (K.extend_valid hz le path.target.start) ⟨ok,read⟩ no

end

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
