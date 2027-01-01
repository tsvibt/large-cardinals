module

public import Cardinals.Triples.RecordRule

/-!
# From a safe signed program and a saved past to qualification

The conclusion names the extension of the original label. No
additional path length is needed to obtain the second exclusion.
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

theorem costs (cert : M.Ready) :
    Costs J.past M.guard M.pos M.neg (J.pull J.Y.pos) (J.pull J.Y.neg) m :=
  OnePair.Rule.costs (J.rule cert (.inl ⟨rfl,rfl,rfl⟩))
    (J.rule cert (.inr ⟨rfl,rfl,rfl⟩)) J.room (fun _ _ _ _ => J.dual cert)

theorem installed (cert : M.Ready) (path : Chain t h (m+1+1+m+1+1) T W)
    (ok : M.dom.valid (point t T 0) a) (old : J.past.holds T a) :
    (Cell.domainAt t k B H hb d h).valid (point t T 0) (M.index (coord t T 0) a) ∧
    (Cell.guard t k B H hb d h).holds W
      ((Cell.domainAt t k B H hb d h).extend (point t T 0) (point t W 0)
        (M.index (coord t T 0) a)) :=
  ⟨(M.admit cert ok).1,M.install_record cert J.eligible (J.costs cert) J.rh path ok old⟩

end Request
end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
