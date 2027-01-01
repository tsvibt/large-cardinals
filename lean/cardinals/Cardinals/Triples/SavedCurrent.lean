module

public import Cardinals.Triples.SavedWrites

/-!
# Current parameters obtained by extension from the actual past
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

def current : Current P.plan.dom P.F where
  get x p := P.F.send 0 0 (coord P.D.t (left p) 0) x (arg p)
  defined := by
    have := P.F.send_defined
    apply DefinableFunction₅.comp (F := P.F.send)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord P.D.t)
      · apply DefinableFunction₁.comp (F := left); infer_instance
      infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := arg); infer_instance
  valid := by
    intro X p ok
    change P.valid X p at ok
    exact P.F.extend_valid (x := P.atLeft p) (y := ⟨X,ok.1.1.1.1⟩) ok.2.2.2.2
      (P.D.t.table.le_of_lt (ok.2.1.1.1.below 0 zero_le)) (fun e => ok.1.2 (congrArg Subtype.val e))
  move := by
    intro f X Y p ok le vis
    change P.valid X p at ok
    let q := P.shift (code P.D.w f.length f.code) p
    obtain ⟨next,moved⟩ := P.step ok f (live_of P.D.hb f le vis)
    change P.F.extend (P.atLeft q) Y (arg q) =
      P.F.push f X Y (P.F.extend (P.atLeft p) X (arg p))
    have vx := P.D.t.table.tie_ne_of_le (P.D.t.table.le_trans (f.grows X) le) vis
    have src : P.D.t.table.le (P.atLeft p) X :=
      P.D.t.table.le_of_lt (ok.2.1.1.1.below 0 zero_le)
    have dst : P.D.t.table.le (P.atLeft q) Y :=
      P.D.t.table.le_of_lt (next.2.1.1.1.below 0 zero_le)
    rw [show arg q = _ from moved.param,
      P.F.extend_push f ok.2.2.2.2 (moved.first 0 zero_le).1 next.2.2.2.1.source.start dst vis,
      P.F.push_extend f ok.2.2.2.2 src vx le vis]

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
