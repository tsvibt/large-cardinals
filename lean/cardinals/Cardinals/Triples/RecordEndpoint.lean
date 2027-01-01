module

public import Cardinals.Triples.RecordDecode

/-!
# Installing first and querying later

Only the future query mentions the pair z. Its two arguments are
taken from the actual fully qualified domain at T.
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

theorem endpoint (cert : M.Ready) (front : Chain t h (m+1+1+m+1+1) S T)
    (ok : M.dom.valid (point t S 0) a) (old : J.past.holds S a) :
    let L := Cell.domainAt t k B H hb d h
    let E := Cell.guard t k B H hb d h
    let R := Row.reads t B H hb (Cell.policy t k B H hb d h)
    let i := L.extend (point t S 0) (point t T 0) (M.index (coord t S 0) a)
    let u := F.extend (point t S 0) (point t T 0) (J.current.get (coord t S 0) a)
    L.valid (point t T 0) i ∧ E.holds T i ∧
    ∀ W z, Chain t h (m+1) T W → (Cell.pairs t k B H hb d h).valid (point t T 0) z →
      E.holds T (π₁ z) → E.holds T (π₂ z) → ¬Outside w i z →
      ∃ b : OnePair.Query V,
        (J.Y.pos.holds T ⟪u,z⟫ ↔ b.yes) ∧ (J.Y.neg.holds T ⟪u,z⟫ ↔ b.opposite) ∧
        (R.pos.holds T ⟪i,z⟫ ↔ b.reads) ∧ (R.pos.K.holds T ⟪i,z⟫ → b.denied) := by
  let L := Cell.domainAt t k B H hb d h
  let X := point t S 0
  let Y := point t T 0
  let f := Action.unit t (point t B H)
  have le : t.table.le X Y := t.table.le_of_lt (front.edge.sep zero_le zero_le)
  have reach : t.table.le (f.fn X) Y := by simpa [f] using le
  have live := front.target.start
  obtain ⟨valid,full⟩ := J.installed cert front ok old
  refine ⟨L.extend_valid valid le live,full,?_⟩
  intro W z path hz left right low
  have good := M.dom.extend_valid ok le live
  have saved := J.past.pass front.edge le_rfl (J.room front.source ok old) ok old
  have eq : L.extend X Y (M.index (coord t S 0) a) =
      M.index (coord t T 0) (M.dom.extend X Y a) :=
    M.push_index cert ok f reach live
  have params : F.extend X Y (J.current.get (coord t S 0) a) =
      J.current.get (coord t T 0) (M.dom.extend X Y a) :=
    (J.current.move f X Y a ok reach live).symm
  rw [eq] at low
  have lo := mt (M.outside (M.here (M.admit cert good).2) z).mpr low
  have gate := (cert.meaning.literal T _ z (path.source.truncate (J.ir.trans J.rh.le))
    good hz).1.mpr ⟨lo,(Cell.guard_iff _ _ _ _ _ _ _).mp left |>.1,
      (Cell.guard_iff _ _ _ _ _ _ _).mp right |>.1⟩
  rw [eq,params]
  exact J.decode cert path good saved hz gate

end Request
end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
