module

public import Cardinals.Triples.SavedPast

/-!
# All saved-past hypotheses from the concrete table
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

open Signs

structure Program (m : V) where
  start : Column P.D.t P.D.H P.D.B
  params : RankTest P.F P.r
  C : RankTest (P.F.prod P.D.K) P.D.h
  safe : Safe C P.Y m
  context : ∀ ⦃X q z⦄, Available P.D.t P.D.H P.D.h P.D.B X →
    P.F.valid (point P.D.t X 0) q → params.holds X q →
    P.D.K.valid (point P.D.t X 0) z → P.low.holds X z → C.holds X ⟪q,z⟫
  inc : P.Y.Increasing (OnePair.right P.F P.R)

def request (G : P.Program m) : Plan.Request P.plan P.F P.r m where
  current := P.current
  past := P.past G.start G.params
  params := G.params
  Y := P.Y
  C := G.C
  ir := P.ir
  rh := P.rh
  originColumn := G.start
  safe := G.safe
  context := G.context
  inc := G.inc
  eligible := by
    intro T p _ ok past
    change P.valid (coord P.D.t T 0) p at ok
    exact past.2.2.1.2
  saved := by
    intro T p _ ok past
    change P.valid (coord P.D.t T 0) p at ok
    exact ⟨left p,right p,arg p,past.1,ok.2.2.2.1,past.2.1,
      (P.D.t.rep.le (P.cut p) (P.atLeft p)).mp past.2.2.1.1,ok.2.2.2.2,rfl,
      G.params.pass (ok.2.2.2.1.trans past.2.1) P.rh.le past.1.start ok.2.2.2.2 past.2.2.2,
      P.writes ok⟩

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
