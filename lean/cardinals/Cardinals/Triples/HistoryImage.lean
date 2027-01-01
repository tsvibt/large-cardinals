module

public import Cardinals.Triples.HistoryHeader

/-!
# Transport the source and its parameters by the same action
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

theorem image_source (src : Column P.D.t P.D.h T) (dst : Column P.D.t P.D.h U)
    (f : Action P.D.t (point P.D.t P.D.B P.D.H)) (go : f.Sends P.D.h T U)
    (placed : P.Deployed m T q i) :
    P.Deployed m U (P.F.push f (point P.D.t T 0) (point P.D.t U 0) q)
      (P.D.L.push f (point P.D.t T 0) (point P.D.t U 0) i) := by
  obtain ⟨result,G,p,ok,past,rfl,rfl⟩ := placed
  let X := point P.D.t T 0
  let Y := point P.D.t U 0
  have le := (go 0 zero_le).1
  have good := P.plan.dom.push_valid (x := X) (y := Y) (a := p) f ok le dst.start
  have old := (P.request G).past.image src dst ok f go past
  have eq : P.D.L.push f X Y (P.plan.index X p) = P.plan.index Y (P.plan.dom.push f X Y p) :=
    P.plan.push_index P.ready (X := X) (Y := Y) ok f le dst.start
  have params := (P.current.move f X Y p ok le dst.start).symm
  have full := P.D.E.image (src.truncate P.D.high) (dst.truncate P.D.high) result.1
    f (go.mono P.D.high) result.2.1
  change P.D.E.holds U (P.D.L.push f X Y (P.plan.index X p)) at full
  change P.Deployed m U (P.F.push f X Y (P.current.get X p)) (P.D.L.push f X Y (P.plan.index X p))
  rw [eq] at full
  rw [eq,params]
  exact P.restore G good old full

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
