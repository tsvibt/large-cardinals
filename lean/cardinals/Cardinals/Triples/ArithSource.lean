module

public import Cardinals.Triples.ArithObservations

/-!
# Source laws for arithmetic records at every live time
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
namespace ArithmeticRecord
open Records OnePair
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}
namespace Trial
variable (D : Trial V)

theorem peer (ok : Active D.t x p) (hy : y ∈ carrier D.w) (eq : level D.w x y) :
    D.obs y p = D.obs x p := by
  have tied (z : V) : D.K.valid y z ↔ D.K.valid x z := by
    have v (a : V) : D.pool.valid D.w y a ↔ D.pool.valid D.w x a :=
      ⟨fun h => D.pool.tied D.t h ok.1.1.1 ⟨eq.2,eq.1⟩,fun h => D.pool.tied D.t h hy eq⟩
    exact and_congr (v (π₁ z)) (v (π₂ z))
  apply mem_ext
  intro i
  simp only [D.mem_obs,entry,tied]

def src : Source V where
  ok := Active D.t
  view x p := ⟪atPos D.t p 5,D.obs x p⟫
  move := move D.t
  ok_def := active_arith D.t
  view_def := by
    have := D.obs_def
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := atPos D.t) <;> infer_instance
    apply DefinableFunction₂.comp (F := D.obs) <;> infer_instance
  move_def := move_def D.t

theorem laws : D.src.Laws D.w where
  legal := by
    intro x p ok
    change Active D.t x p at ok
    change x ∈ carrier D.w ∧ π₁ ⟪atPos D.t p 5,D.obs x p⟫ ∈ carrier D.w
    rw [pi₁_pair]
    exact ⟨ok.1.1.1,(point D.t (π₂ p) 5).property⟩
  peer := by
    intro x p y ok hy eq
    change Active D.t x p at ok
    refine ⟨ok.peer hy eq,?_⟩
    exact congrArg (fun o => ⟪atPos D.t p 5,o⟫) (D.peer ok hy eq)
  image := by
    intro x p f y ok live
    change Active D.t x p at ok
    exact ⟨(ok.1.1.push D.hb live).2,live.2.2.1⟩
  still := fun ok live back => still (t := D.t) (hb := D.hb) ok.1 live back
  fixed := fun ok live fix =>
    fixed_at (t := D.t) (hb := D.hb) ok.1.1 live.1 ok.1.1.1 ok.1.1.2.2.2.2 fix
  compose := fun ok l m hc comp => compose (t := D.t) (hb := D.hb) ok.1 l m hc comp

def head : Header (headers D.t D.B D.H D.hb D.src D.laws) 5 where
  spine := pi₂
  arith := by infer_instance
  above := by
    intro X p ok
    change Active D.t X p at ok
    exact D.t.table.lt_trans (ok.1.1.above D.hb) ok.1.1.gap
  move := by
    intro X Y p ok f le vis i hi
    change Active D.t X p at ok
    have step := (ok.1.1.push D.hb (live_of D.hb f le vis)).1
    exact (at_action f (point D.t (π₂ p) i)
      (point D.t (π₂ (move D.t (code D.w f.length f.code) p)) i).property).mp (step.2.2 i hi)
  same := by
    intro X Y p ok _ _
    change Active D.t X p at ok
    exact congrArg pi₂ ok.1.2

def layout : Layout D.t 5 D.B D.H D.hb (plain V) D.h where
  src := D.src
  laws := D.laws
  head := D.head
  room := by norm_num
  high := D.high


end Trial

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
