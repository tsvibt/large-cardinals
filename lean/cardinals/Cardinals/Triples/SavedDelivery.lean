module

public import Cardinals.Triples.SavedDelay

/-!
# Two actual answers on the transported label and pair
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

def Agrees (yes no hit miss : Prop) :=
  (yes → hit ∧ ¬miss) ∧ (no → miss ∧ ¬hit)

theorem on_header (G : P.Program m) (path : Chain P.D.t P.D.h (m+1) T W)
    (tail : Chain P.D.t P.D.h (m+1) W Z)
    (ok : P.valid (coord P.D.t T 0) p) (past : (P.request G).past.holds T p)
    (hz : P.D.K.valid (point P.D.t T 0) z) (gate : P.plan.guard.holds T ⟪p,z⟫) :
    let a := ⟪P.current.get (coord P.D.t T 0) p,z⟫
    let b := ⟪P.plan.dom.extend (point P.D.t T 0) (point P.D.t W 0) p,
             P.D.K.extend (point P.D.t T 0) (point P.D.t W 0) z⟫
    Agrees (P.Y.pos.holds T a) (P.Y.neg.holds T a)
      (P.plan.pos.holds W b) (P.plan.neg.holds W b) := by
  let J := P.request G
  have l : J.Side P.plan.pos J.Y.pos J.Y.neg := .inl ⟨rfl,rfl,rfl⟩
  have rgt : J.Side P.plan.neg J.Y.neg J.Y.pos := .inr ⟨rfl,rfl,rfl⟩
  have first := delayed (J.rule P.ready l) J.room path tail ok past hz gate
  have second := delayed (J.rule P.ready rgt) J.room path tail ok past hz gate
  have pos := J.pull_hit (T := T) (a := p) (z := z) J.Y.pos
  have neg := J.pull_hit (T := T) (a := p) (z := z) J.Y.neg
  exact ⟨fun h => ⟨first.1 (pos.mpr h),second.2 (pos.mpr h)⟩,
    fun h => ⟨second.1 (neg.mpr h),first.2 (neg.mpr h)⟩⟩

def later (T W i z : V) :=
  ⟪P.D.L.extend (point P.D.t T 0) (point P.D.t W 0) i,
    P.D.K.extend (point P.D.t T 0) (point P.D.t W 0) z⟫

theorem delivery (placed : P.Deployed m T q i)
    (path : Chain P.D.t P.D.h (m+1) T W) (tail : Chain P.D.t P.D.h (m+1) W Z)
    (hz : P.D.K.valid (point P.D.t T 0) z) (l : P.D.E.holds T (π₁ z))
    (rgt : P.D.E.holds T (π₂ z)) (low : ¬Outside P.D.w i z) :
    Agrees (P.Y.pos.holds T ⟪q,z⟫) (P.Y.neg.holds T ⟪q,z⟫)
      (P.D.rows.pos.holds W (P.later T W i z)) (P.D.rows.neg.holds W (P.later T W i z)) := by
  obtain ⟨_,G,p,ok,past,rfl,rfl⟩ := placed
  have short := P.ir.trans P.rh.le
  have lo := mt (P.plan.outside (P.plan.here (P.admit ok).2.1) z).mpr low
  have gate := (P.ready.meaning.literal T p z (path.source.truncate short)
    ok hz).1.mpr ⟨lo,(Cell.guard_iff _ _ _ _ _ _ _).mp l |>.1,
      (Cell.guard_iff _ _ _ _ _ _ _).mp rgt |>.1⟩
  have signs := P.on_header G path tail ok past hz gate
  let X := point P.D.t T 0
  let Y := point P.D.t W 0
  have le : P.D.t.table.le X Y := P.D.t.table.le_of_lt (path.edge.sep zero_le zero_le)
  have good := P.plan.dom.extend_valid (x := X) (y := Y) (a := p) ok le path.target.start
  have next := P.D.K.extend_valid hz le path.target.start
  have eq : P.D.L.extend (point P.D.t T 0) (point P.D.t W 0) (P.plan.index (coord P.D.t T 0) p) =
      P.plan.index (coord P.D.t W 0) (P.plan.dom.extend X Y p) :=
    P.plan.push_index P.ready (X := X) (Y := Y) ok (.unit P.D.t (point P.D.t P.D.B P.D.H))
      (by simpa using le) path.target.start
  have read := (P.plan.read_index P.ready (S := W) good (path.target.truncate short) next).1
  unfold later
  rw [eq]
  exact ⟨fun h => ⟨read.1.mpr (signs.1 h).1,mt read.2.mp (signs.1 h).2⟩,
    fun h => ⟨read.2.mpr (signs.2 h).1,mt read.1.mp (signs.2 h).2⟩⟩

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
