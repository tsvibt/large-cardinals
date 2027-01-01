module

public import Cardinals.Triples.RecordCompute
public import Cardinals.Triples.TupleArithmetic

/-!
# Canonical representatives by arithmetic minimization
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

def Minimal (P : V → Prop) (x : V) := P x ∧ ∀ y, P y → x ≤ y

theorem has_min {P : V → Prop} (ar : ℒₒᵣ-predicate P) (ex : ∃ z, P z) :
    ∃ x, Minimal P x := by
  by_contra bad
  have step : ∀ n : V, ∀ y < n, ¬P y := by
    apply Descent.induction
    · apply Definable.all
      apply Definable.imp
      · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
      apply Definable.not
      apply DefinablePred.comp (P := P); infer_instance
    · intro y lt
      exact (lt.not_ge zero_le).elim
    intro n ih y lt good
    rcases (lt_succ_iff_le.mp lt).lt_or_eq with small|rfl
    · exact ih _ small good
    exact bad ⟨y,good,fun z hz => le_of_not_gt (fun e => ih _ e hz)⟩
  obtain ⟨z,hz⟩ := ex
  exact step (z+1) z (lt_add_one _) hz

def pick (P : V → Prop) : V := open Classical in
  if h : ∃ z, Minimal P z then Classical.choose h else 0

theorem picked {P : V → Prop} (ar : ℒₒᵣ-predicate P) (ex : ∃ z, P z) :
    Minimal P (pick P) := by
  unfold pick
  split
  · exact Classical.choose_spec _
  exact (‹¬∃ z, Minimal P z› (has_min ar ex)).elim

theorem pick_iff {P : V → Prop} (ar : ℒₒᵣ-predicate P) :
    x = pick P ↔ Minimal P x ∨ ((¬∃ z, P z) ∧ x = 0) := by
  by_cases ex : ∃ z, P z
  · have h := picked ar ex
    refine ⟨fun e => .inl (e.symm ▸ h),?_⟩
    rintro (m|m)
    · exact le_antisymm (m.2 _ h.1) (h.2 _ m.1)
    exact (m.1 ex).elim
  have no : ¬∃ z, Minimal P z := fun ⟨z,h⟩ => ex ⟨z,h.1⟩
  rw [pick,dite_eq_right no]
  exact ⟨fun e => .inr ⟨ex,e⟩,fun h => h.elim (fun m => (no ⟨_,m⟩).elim) And.right⟩

theorem pick_def (P : V → V → V → Prop) (ar : ℒₒᵣ-relation₃ P) :
    ℒₒᵣ-function₂[V] (fun a b => pick (P a b)) := by
  have graphAr : ℒₒᵣ-relation₃[V] (fun x a b =>
      (P a b x ∧ ∀ y, P a b y → x ≤ y) ∨ ((¬∃ y, P a b y) ∧ x = 0)) := by
    apply Definable.or
    · apply Definable.and
      · apply DefinableRel₃.comp (P := P) <;> infer_instance
      apply Definable.all
      apply Definable.imp
      · apply DefinableRel₃.comp (P := P) <;> infer_instance
      apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply Definable.exs
      apply DefinableRel₃.comp (P := P) <;> infer_instance
    apply DefinableRel.comp (P := Eq) <;> infer_instance
  refine graphAr.of_iff fun env => ?_
  have d : ℒₒᵣ-predicate (P (env 1) (env 2)) := by
    apply DefinableRel₃.comp (P := P) <;> infer_instance
  exact pick_iff d

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
