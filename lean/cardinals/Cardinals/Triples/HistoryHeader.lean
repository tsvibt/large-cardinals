module

public import Cardinals.Triples.HistoryClock

/-!
# Recover a deployed source at the present column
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
namespace Job
variable (P : Job V)

theorem restore (G : P.Program m) (ok : P.valid (coord P.D.t T 0) p)
    (past : (P.request G).past.holds T p)
    (full : P.D.E.holds T (P.plan.index (coord P.D.t T 0) p)) :
    P.Deployed m T (P.current.get (coord P.D.t T 0) p)
      (P.plan.index (coord P.D.t T 0) p) := by
  have data := P.admit ok
  refine ⟨⟨data.1,full,data.2.2,?_,?_⟩,G,p,ok,past,rfl,rfl⟩
  · have addr : boundary (P.plan.index (coord P.D.t T 0) p) = π₁ (face p) :=
      (P.plan.addr (P.plan.here data.2.1)).trans (P.address _ p)
    rw [addr]
    exact ok.1.1.1.2.2.1
  intro W z path hz l rgt low
  have lo := mt (P.plan.outside (P.plan.here data.2.1) z).mpr low
  have gate := (P.ready.meaning.literal T p z (path.source.truncate (P.ir.trans P.rh.le))
    ok hz).1.mpr ⟨lo,(Cell.guard_iff _ _ _ _ _ _ _).mp l |>.1,
      (Cell.guard_iff _ _ _ _ _ _ _).mp rgt |>.1⟩
  exact (P.request G).decode P.ready path ok past hz gate

theorem advance_source (av : Available P.D.t P.D.H P.D.h P.D.B T)
    (edge : Edge P.D.t P.D.h T U) (placed : P.Deployed m T q i) :
    P.Deployed m U (P.F.extend (point P.D.t T 0) (point P.D.t U 0) q)
      (P.D.L.extend (point P.D.t T 0) (point P.D.t U 0) i) := by
  obtain ⟨result,G,p,ok,past,rfl,rfl⟩ := placed
  let X := point P.D.t T 0
  let Y := point P.D.t U 0
  let f := Action.unit P.D.t (point P.D.t P.D.B P.D.H)
  have le : P.D.t.table.le X Y := P.D.t.table.le_of_lt (edge.sep zero_le zero_le)
  have go : P.D.t.table.le (f.fn X) Y := by simpa only [f,Action.unit_apply] using le
  have dst := edge.target.start
  have good := P.plan.dom.extend_valid (x := X) (y := Y) (a := p) ok le dst
  have old := (P.request G).past.pass edge le_rfl av.start ok past
  have eq : P.D.L.extend X Y (P.plan.index X p) = P.plan.index Y (P.plan.dom.extend X Y p) :=
    P.plan.push_index P.ready (X := X) (Y := Y) ok f go dst
  have params : P.F.extend X Y (P.current.get X p) = P.current.get Y (P.plan.dom.extend X Y p) :=
    (P.current.move f X Y p ok go dst).symm
  have full := P.D.E.pass edge P.D.high av.start result.1 result.2.1
  change P.D.E.holds U (P.D.L.extend X Y (P.plan.index X p)) at full
  change P.Deployed m U (P.F.extend X Y (P.current.get X p)) (P.D.L.extend X Y (P.plan.index X p))
  rw [eq] at full
  rw [eq,params]
  exact P.restore G good old full

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
