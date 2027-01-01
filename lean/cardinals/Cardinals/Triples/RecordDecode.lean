module

public import Cardinals.Triples.RecordReject

/-!
# One query for both formula signs, raw reading and denial

This is the trial-level input for Reading.Decodes. The witness
uses the admitted index even if qualification of this particular
header has not yet been established.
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

theorem decode (cert : M.Ready) (path : Chain t h (m+1) T W)
    (ok : M.dom.valid (point t T 0) a) (old : J.past.holds T a)
    (hz : (Cell.pairs t k B H hb d h).valid (point t T 0) z)
    (gate : M.guard.holds T ⟪a,z⟫) :
    let R := Row.reads t B H hb (Cell.policy t k B H hb d h)
    let i := M.index (coord t T 0) a
    let u := J.current.get (coord t T 0) a
    ∃ b : OnePair.Query V,
      (J.Y.pos.holds T ⟪u,z⟫ ↔ b.yes) ∧ (J.Y.neg.holds T ⟪u,z⟫ ↔ b.opposite) ∧
      (R.pos.holds T ⟪i,z⟫ ↔ b.reads) ∧ (R.pos.K.holds T ⟪i,z⟫ → b.denied) := by
  obtain ⟨O,D,q,av,first,last,cut,hq,eq,params,writes⟩ := J.saved path.source ok old
  have col := path.source.truncate (J.ir.trans J.rh.le)
  have le := t.table.le_trans cut (t.table.le_of_lt ((first.trans last).sep zero_le zero_le))
  obtain ⟨roll,low⟩ := M.input_rollback cert col ok hz gate le
  let b : OnePair.Query V :=
    ⟨graph w,unit w,carrier w,t,B,H,h,r,m,O,D,T,W,q,z,M.start a,F,
      Cell.pairs t k B H hb d h,priorOrder t k B H hb d h,lowInputs t k B H hb d h,
      J.params,J.Y.pos,J.Y.neg,J.ir,J.rh,J.originColumn,av,first,last,path,M.head.above ok,
      cut,hq,hz,roll,(inputs t k B H hb d h).pair_trans t hb,
      increasing_of_right J.inc.1,increasing_of_right J.inc.2,J.safe.excludes J.context,
      eq ▸ params,low⟩
  have side : J.Side M.pos J.Y.pos J.Y.neg := .inl ⟨rfl,rfl,rfl⟩
  have hit := J.signed cert side writes col (t.table.le_refl _) ok
    (M.dom.extend_tied ok (t.table.tie_refl _) path.source.start) hz gate
  have agree := M.read_index cert ok col hz
  refine ⟨b,?_,?_,agree.1.1.trans hit,?_⟩
  · exact iff_of_eq (congrArg (fun u => J.Y.pos.holds T ⟪u,z⟫) eq)
  · exact iff_of_eq (congrArg (fun u => J.Y.neg.holds T ⟪u,z⟫) eq)
  intro no j fix vis X dst send
  exact J.reject cert writes path.source ok hz gate (agree.2.1.mp no) j fix vis dst send

end Request
end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
