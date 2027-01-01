module

public import Cardinals.Triples.RecordInstall

/-!
# Both signs on the admitted record

This includes rejection at the next rank. The witnesses of a
failed rejection can be at a different time from the given input.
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

theorem read_index (cert : M.Ready) (ok : M.src.ok (coord t S 0) p)
    (col : Column t (1+1) S)
    (hz : (Cell.pairs t k B H hb d h).valid (point t S 0) z) :
    let R := Row.reads t B H hb (Cell.policy t k B H hb d h)
    let a := M.index (coord t S 0) p
    ((R.pos.holds S ⟪a,z⟫ ↔ M.pos.holds S ⟪p,z⟫) ∧
      (R.neg.holds S ⟪a,z⟫ ↔ M.neg.holds S ⟪p,z⟫)) ∧
    ((R.pos.K.holds S ⟪a,z⟫ ↔ M.pos.K.holds S ⟪p,z⟫) ∧
      (R.neg.K.holds S ⟪a,z⟫ ↔ M.neg.K.holds S ⟪p,z⟫)) := by
  have rep := (M.admit cert ok).2
  exact ⟨M.hits cert.meaning ok (M.here rep) col hz,M.denials cert.meaning ok rep hz⟩

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
