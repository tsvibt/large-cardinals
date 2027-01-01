module

public import Cardinals.Triples.TupleQualified

/-!
# Numerical inputs for the predecessor relation on all labels

Positive labels have top strictly above the base. Pushes can change
a numerical label's index but they preserve its value. Zero exists
at every available start, independently of the positive headers.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Cell
open Signs
variable {w : V} (t : Valid false (graph w) (unit w) (carrier w))
    (k B H : V) (hb : (point t B H).val = base w) (d : LabelsPA.Filter V) (h : V)
    {x y : Labels (carrier w)} {S U a z : V}

theorem zero_at (start : Column t H B) (av : Available t H h B S) :
    ∃! z, Ground.CodeAt t H B (policy t k B H hb d h) (point t S 0) 0 z := by
  apply (Ground.exact_domain t hb H B _ (point t S 0).property).mp
  have low : H-1 ≤ H := by simp
  apply (present_iff t H B 0 (point t S 0)).mpr
  exact ⟨B,Chain.nil (start.truncate low),t.table.lt_of_le_of_lt (start.mono low le_rfl) av.start⟩

theorem is_base (ha : (domainAt t k B H hb d h).valid x a) (f : Action t (point t B H))
    (xy : t.table.le (f.fn x) y) (vy : y ≠ t.table.e) :
    π₁ ((domainAt t k B H hb d h).push f x y a) = base w ↔ π₁ a = base w := by
  let D := policy t k B H hb d h
  constructor
  · intro after
    by_contra pos
    let P := Ground.pool t H B D
    have test : (Ground.policy t H B D).test w (P.prior w x a) x a :=
      (P.fields t ha).2.2.2.2.2
    have strict : ¬leq w (π₁ a) (base w) := ((test.2 pos).2).2.2.1
    have mem := (((P.valid_iff _ _ _).mp ha).2.1)
    let c : Labels (carrier w) := ⟨π₁ a,mem⟩
    have eq := ((Ground.policy t H B D).restricted.ordered.signed.stable t ha
      _ _ (live_of hb f xy vy)).1
    change level w (π₁ ((domainAt t k B H hb d h).push f x y a))
      (zget (code w f.length f.code) c) at eq
    rw [after,eval_action f c,← hb] at eq
    have le := ((t.rep.tied (point t B H) (f.fn c)).mp eq).2
    apply strict
    rw [← hb]
    exact (t.rep.le c (point t B H)).mpr (t.table.le_trans (f.grows c) le)
  intro lo
  have p : Ground.CodeAt t H B D x (LabelsPA.fieldAt a 5) a := ⟨ha,lo,rfl⟩
  exact (Ground.push_number t hb H B D f p xy vy).2.1

def smaller (w a : V) :=
  π₁ (π₁ a) = base w ∧ LabelsPA.fieldAt (π₁ a) 5 < LabelsPA.fieldAt (π₂ a) 5

instance smaller_def : ℒₒᵣ-relation[V] smaller := by
  unfold smaller
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := base); infer_instance
  apply DefinableRel.comp (P := (· < ·))
  · apply DefinableFunction₂.comp (F := LabelsPA.fieldAt)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply DefinableFunction₂.comp (F := LabelsPA.fieldAt)
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

theorem push_any {b : Labels (carrier w)} {L M : Slots t b} (f : Action t b)
    (x y : Labels (carrier w)) (a : V) :
    (L.prod M).push f x y a = ⟪L.push f x y (π₁ a),M.push f x y (π₂ a)⟫ := by
  rfl

theorem smaller_push (ha : ((domainAt t k B H hb d h).prod (domainAt t k B H hb d h)).valid x a)
    (f : Action t (point t B H)) (xy : t.table.le (f.fn x) y) (vy : y ≠ t.table.e)
    (lo : π₁ (π₂ a) = base w) :
    smaller w (((domainAt t k B H hb d h).prod (domainAt t k B H hb d h)).push f x y a) ↔
      smaller w a := by
  let D := policy t k B H hb d h
  have p : Ground.CodeAt t H B D x (LabelsPA.fieldAt (π₂ a) 5) (π₂ a) := ⟨ha.2,lo,rfl⟩
  have pv := (Ground.push_number t hb H B D f p xy vy).2.2
  unfold smaller
  rw [push_any,pi₁_pair,pi₂_pair,is_base t k B H hb d h ha.1 f xy vy]
  by_cases left : π₁ (π₁ a) = base w
  · have q : Ground.CodeAt t H B D x (LabelsPA.fieldAt (π₁ a) 5) (π₁ a) := ⟨ha.1,left,rfl⟩
    have qv := (Ground.push_number t hb H B D f q xy vy).2.2
    change LabelsPA.fieldAt ((domainAt t k B H hb d h).push f x y (π₁ a)) 5 = _ at qv
    change LabelsPA.fieldAt ((domainAt t k B H hb d h).push f x y (π₂ a)) 5 = _ at pv
    rw [qv,pv]
  simp [left]

end Cell

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end