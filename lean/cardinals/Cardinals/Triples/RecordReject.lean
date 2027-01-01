module

public import Cardinals.Triples.RecordDenialImage

/-!
# From a rank-three denial to the actual one-pair rejection

The argument keeps the same old parameters at every image fixing
below the query time. It applies whether or not a positive token
is available on the selected history.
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
    {hb : (point t B H).val = LabelsPA.base w} {d : LabelsPA.Filter V}
namespace Plan
variable {M : Records.Plan t k B H hb d h}
open Signs
variable {F : Slots t (point t B H)} {m T W O D q : V}
namespace Request
variable (J : Request M F r m)

theorem reject (cert : M.Ready) (writes : M.Writes J.Y T a O D q) (col : Column t h T)
    (ok : M.dom.valid (point t T 0) a)
    (hz : (Cell.pairs t k B H hb d h).valid (point t T 0) z)
    (gate : M.guard.holds T ⟪a,z⟫) (no : M.pos.K.holds T ⟪a,z⟫)
    (j : Action t (point t B H)) (fix : t.table.Fix j.fn (point t T 0))
    (vis : j.fn (point t T (1+1+1)) ≠ t.table.e)
    (dst : Column t (1+1) S) (send : j.Sends (1+1) T S) :
    ¬OnePair.Read (priorOrder t k B H hb d h) (lowInputs t k B H hb d h)
      J.Y.neg (M.start a) O D q S
      ((Cell.pairs t k B H hb d h).extend (point t T 0) (point t S 0) z) := by
  let K := Cell.pairs t k B H hb d h
  have le := (send 0 zero_le).1
  have advance := t.table.le_trans (j.grows _) le
  have valid := (M.dom.prod_valid K _ _ _).mpr ⟨ok,hz⟩
  have both := M.guard.image (col.truncate (J.ir.trans J.rh.le)) dst valid j send gate
  have high := lt_iff_succ_le.mp (lt_of_le_of_lt J.ir J.rh)
  have miss := deny_image M.pos (col.truncate high) valid no j vis dst send
  rw [(M.dom.prod K).push_fixed j valid fix le dst.start,Slots.prod_extend] at both miss
  have side : J.Side M.pos J.Y.pos J.Y.neg := .inl ⟨rfl,rfl,rfl⟩
  exact mt (J.signed cert side writes dst advance (M.dom.extend_valid ok advance dst.start)
    rfl (K.extend_valid hz advance dst.start) both).mpr miss

end Request
end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
