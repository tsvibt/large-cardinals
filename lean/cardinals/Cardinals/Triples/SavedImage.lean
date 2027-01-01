module

public import Cardinals.Triples.SavedMotion

/-!
# Preservation of all saved coordinates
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
namespace Wide

namespace ReadyAt
variable (hp : ReadyAt t h x p)
include hp

theorem col : Column t h (π₂ p) := (col_iff t).mp hp.2.1.2.1

theorem above (e : (point t B H).val = base w) :
    t.table.lt (point t B H) ⟨π₁ p,hp.2.1.1⟩ := by
  intro bad
  have ge := (t.rep.le ⟨π₁ p,hp.2.1.1⟩ (point t B H)).mpr bad
  rw [e] at ge
  exact hp.2.2.1 ge

theorem gap : t.table.lt ⟨π₁ p,hp.2.1.1⟩ (point t (π₂ p) 0) :=
  fun bad => hp.2.2.2.1 ((t.rep.le (point t (π₂ p) 0) ⟨π₁ p,hp.2.1.1⟩).mpr bad)

theorem last : t.table.lt (point t (π₂ p) h) ⟨x,hp.1⟩ :=
  fun bad => hp.2.2.2.2 ((t.rep.le ⟨x,hp.1⟩ (point t (π₂ p) h)).mpr bad)

theorem below (i : V) (hi : i ≤ h) : t.table.lt (point t (π₂ p) i) ⟨x,hp.1⟩ :=
  t.table.lt_of_le_of_lt (hp.col.mono hi le_rfl) hp.last

theorem push (e : (point t B H).val = base w) (live : Live w f x y) :
    Target t h f p (move t h f p) ∧ Ok t h y (move t h f p) := by
  let X : Labels (carrier w) := ⟨x,hp.1⟩
  let Y : Labels (carrier w) := ⟨y,live.2.1⟩
  let I : Labels (carrier w) := ⟨π₁ p,hp.2.1.1⟩
  obtain ⟨j,rfl,le,vy⟩ := Plan.action (hb := e) (X := X) (Y := Y) live
  let F := code w j.length j.code
  have vx := t.table.tie_ne_of_le le vy
  have small := j.map.strict hp.last vx
  obtain ⟨A,ca,send⟩ := j.image hp.col (t.table.ne_of_lt small)
  have ex : ∃ q, Target t h F p q := by
    refine ⟨⟪(j.fn I).val,clip w h A⟫,?_⟩
    simp only [Target,Basic,atPos,pi₁_pair,pi₂_pair]
    refine ⟨⟨(j.fn I).property,clean_clip ca⟩,
      (at_action j I (j.fn I).property).mpr (t.table.tie_refl _),?_⟩
    intro i hi
    unfold coord
    rw [point_clip ca hi]
    exact (at_action j (point t (π₂ p) i) (point t A i).property).mpr (send i hi)
  have ar : ℒₒᵣ-predicate (Target t h F p) := by
    apply DefinableRel₃.comp (P := Target t h) <;> infer_instance
  let q := move t h F p
  have got : Target t h F p q := (ArithmeticRecord.picked ar ex).1
  let J : Labels (carrier w) := ⟨π₁ q,got.1.1⟩
  have edge := (at_action j I got.1.1).mp got.2.1
  have sent : j.Sends h (π₂ p) (π₂ q) := fun i hi =>
    (at_action j (point t (π₂ p) i) (point t (π₂ q) i).property).mp (got.2.2 i hi)
  have ne := t.table.tie_ne_of_le (j.map.le (t.table.le_of_lt (hp.below 0 zero_le))) vx
  have left : t.table.lt (point t B H) J :=
    t.table.lt_of_lt_of_le (hp.above e) (t.table.le_trans (j.grows _) edge.1)
  have mid : t.table.lt J (point t (π₂ q) 0) :=
    t.table.lt_of_le_of_lt edge.2
      (t.table.lt_of_lt_of_le (j.map.strict hp.gap ne) (sent 0 zero_le).1)
  have right : t.table.lt (point t (π₂ q) h) Y :=
    t.table.lt_of_le_of_lt (sent h le_rfl).2 (t.table.lt_of_lt_of_le small le)
  refine ⟨got,⟨live.2.1,got.1,?_,fun h => mid ((t.rep.le (point t (π₂ q) 0) J).mp h),
    fun bad => right ((t.rep.le Y (point t (π₂ q) h)).mp bad)⟩,(move_eq hp.2.1 got live.1 e).symm⟩
  intro h
  exact left ((t.rep.le J (point t B H)).mp (by rw [e]; exact h))

end ReadyAt

end Wide
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
