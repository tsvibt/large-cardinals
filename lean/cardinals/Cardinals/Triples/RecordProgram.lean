module

public import Cardinals.Triples.RecordRequest

/-!
# Applying the formula on the saved parameters

A single safe program supplies the direct and dual clashes. Because
the saved past is available already at the current time, there is
no additional charge for decoding it.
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

abbrev liftPair := J.current.withPair (Cell.pairs t k B H hb d h)

def pull (P : RankTest (F.prod (Cell.pairs t k B H hb d h)) r) := J.liftPair.pull P

theorem get_pair : J.liftPair.get x ⟪a,z⟫ = ⟪J.current.get x a,z⟫ := by
  simp only [liftPair,Current.withPair,pi₁_pair,pi₂_pair]

theorem pull_hit (P : RankTest (F.prod (Cell.pairs t k B H hb d h)) r) :
    (J.pull P).holds T ⟪a,z⟫ ↔ P.holds T ⟪J.current.get (coord t T 0) a,z⟫ := by
  change P.holds T (J.liftPair.get _ _) ↔ _
  rw [J.get_pair]

theorem room : OpenStart J.past := by
  intro T a col ok old
  obtain ⟨_,_,_,av,first,last,_⟩ := J.saved col ok old
  exact ((av.next first).next last).start

theorem dual (cert : M.Ready) (path : Chain t h m T W) (ok : M.dom.valid (point t T 0) a)
    (old : J.past.holds T a) (hz : (Cell.pairs t k B H hb d h).valid (point t T 0) z)
    (gate : M.guard.holds T ⟪a,z⟫)
    (pos : (J.pull J.Y.pos).K.holds T ⟪a,z⟫)
    (neg : (J.pull J.Y.neg).K.holds T ⟪a,z⟫) : False := by
  obtain ⟨_,_,_,av,first,last,_,_,_,params,_⟩ := J.saved path.source ok old
  have ready := (av.next first).next last
  have col := path.source.truncate (J.ir.trans J.rh.le)
  have low := ((cert.meaning.literal T a z col ok hz).1.mp gate).2
  have good := J.current.valid _ _ ok
  have valid := (M.dom.prod_valid (Cell.pairs t k B H hb d h) _ _ _).mpr ⟨ok,hz⟩
  have hp := (J.liftPair.denial J.Y.pos valid).mp pos
  have hn := (J.liftPair.denial J.Y.neg valid).mp neg
  rw [J.get_pair] at hp hn
  exact J.safe.dual ready path ((F.prod_valid _ _ _ _).mpr ⟨good,hz⟩)
    (J.context ready good params hz low) ⟨hp,hn⟩

end Request
end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
