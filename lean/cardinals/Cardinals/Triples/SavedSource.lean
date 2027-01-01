module

public import Cardinals.Triples.SavedObservations

/-!
# An arithmetic source at tied observation times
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

theorem mark_peer (N : P.Test) (hx : x ∈ carrier P.D.w) (hy : y ∈ carrier P.D.w)
    (eq : level P.D.w x y) : P.mark N x p r s z → P.mark N y p r s z := by
  rintro ⟨T,c,old,rest⟩
  exact ⟨T,c,⟨before_trans P.D.t (point P.D.t T 0).property hx hy old.1 eq.1,
    before_trans P.D.t hy hx (point P.D.t T 0).property eq.2 old.2⟩,rest⟩

theorem peer (ok : P.valid x p) (hy : y ∈ carrier P.D.w) (eq : level P.D.w x y) :
    P.obs y p = P.obs x p := by
  have hx := ok.1.1.1.1
  have tied (z : V) : P.D.K.valid y z ↔ P.D.K.valid x z := by
    have v (a : V) : P.D.pool.valid P.D.w y a ↔ P.D.pool.valid P.D.w x a :=
      ⟨fun h => P.D.pool.tied P.D.t h hx ⟨eq.2,eq.1⟩,fun h => P.D.pool.tied P.D.t h hy eq⟩
    exact and_congr (v (π₁ z)) (v (π₂ z))
  have same (N : P.Test) (r s z : V) : P.mark N y p r s z ↔ P.mark N x p r s z :=
    ⟨P.mark_peer N hy hx ⟨eq.2,eq.1⟩,P.mark_peer N hx hy eq⟩
  apply mem_ext
  intro i
  simp only [P.mem_obs,entry,tied,answers,same]

def src : Source V where
  ok := P.valid
  view x p := ⟪atPos P.D.t (face p) 5,P.obs x p⟫
  move := P.shift
  ok_def := P.valid_def
  view_def := by
    have := P.obs_def
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := atPos P.D.t)
      · apply DefinableFunction₁.comp (F := face); infer_instance
      infer_instance
    apply DefinableFunction₂.comp (F := P.obs) <;> infer_instance
  move_def := P.shift_def

theorem laws : P.src.Laws P.D.w where
  legal := by
    intro x p ok
    change P.valid x p at ok
    change x ∈ carrier P.D.w ∧ π₁ ⟪atPos P.D.t (face p) 5,P.obs x p⟫ ∈ carrier P.D.w
    rw [pi₁_pair]
    exact ⟨ok.1.1.1.1,(point P.D.t (spine p) 5).property⟩
  peer := by
    intro x p y ok hy eq
    change P.valid x p at ok
    refine ⟨⟨ok.1.peer hy eq,ok.2.1.peer hy eq,ok.2.2.1.peer hy eq,ok.2.2.2⟩,?_⟩
    exact congrArg (fun o => ⟪atPos P.D.t (face p) 5,o⟫) (P.peer ok hy eq)
  image := fun ok l => P.image ok l
  still := fun ok l back => P.still ok l back
  fixed := fun ok l fix => (P.stationary ok l fix).trans (P.unit_shift ok).symm
  compose := fun ok l u hc eq => P.comp ok l u hc eq

def head : Header (headers P.D.t P.D.B P.D.H P.D.hb P.src P.laws) 5 where
  spine := Job.spine
  arith := by infer_instance
  above := by
    intro X p ok
    change P.valid X p at ok
    exact P.D.t.table.lt_trans (ok.1.1.1.above P.D.hb) ok.1.1.1.gap
  move := by
    intro X Y p ok f le vis
    exact (P.step ok f (live_of P.D.hb f le vis)).2.cell
  same := by
    intro X Y p ok _ _
    exact congrArg Job.spine (P.unit_shift ok)

def layout : Layout P.D.t 5 P.D.B P.D.H P.D.hb (plain V) P.D.h where
  src := P.src
  laws := P.laws
  head := P.head
  room := by norm_num
  high := P.D.high

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
