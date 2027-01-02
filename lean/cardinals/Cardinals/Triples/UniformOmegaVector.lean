module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Term.Coding

/-! Bound variables moved past the argument slots of a direct interpretation.
The context length is internal. The offset is fixed by the operator. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.UniformOmega

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def offsetPlan (d : ℕ) : PR.Blueprint 0 where
  zero := .mkSigma “y. y = 0”
  succ := .mkSigma “y ih n. ∃ t, !qqBvarDef t (n + ↑d) ∧ !concatDef y ih t”

def offsetRec (d : ℕ) : PR.Construction V (offsetPlan d) where
  zero _ := 0
  succ _ n ih := concat ih (^#(n + ↑d))
  zero_defined := .mk fun v => by simp [offsetPlan]
  succ_defined := .mk fun v => by simp [offsetPlan]

def offset (d : ℕ) (n : V) : V := (offsetRec d).result ![] n

def offsetGraph (d : ℕ) := (offsetPlan d).resultDef

instance offset_defined (d : ℕ) : 𝚺ᴬ₁-Function₁ (offset d : V → V) via offsetGraph d :=
  .mk fun v => by
    rw [offsetGraph, (offsetRec d).result_defined_iff]
    simp [offset, Matrix.empty_eq]

instance offset_definable (d : ℕ) : 𝚺ᴬ₁-Function₁ (offset d : V → V) :=
  (offset_defined d).to_definable

@[simp] theorem offset_zero (d : ℕ) : offset d (0 : V) = 0 :=
  (offsetRec d).result_zero _

@[simp] theorem offset_succ (d : ℕ) (n : V) :
    offset d (n+1) = concat (offset d n) (^#(n + ↑d)) :=
  (offsetRec d).result_succ _ _

@[simp] theorem len_offset (d : ℕ) (n : V) : len (offset d n) = n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [ih]

theorem nth_offset (d : ℕ) (n : V) : ∀ i < n, (offset d n).[i] = ^#(i + ↑d) := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    intro i hi
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with h | rfl
    · rw [offset_succ, concat_nth_lt _ _ (by simpa using h)]
      exact ih i h
    · rw [offset_succ, concat_nth_len' _ _ (by simp)]

variable {L : Language} [L.Encodable] [L.LORDefinable]

theorem offset_typed (d : ℕ) (n : V) :
    IsSemitermVec L n (n + ↑d) (offset d n) := by
  apply IsSemitermVec.iff.mpr
  refine ⟨by simp, fun i hi => ?_⟩
  rw [nth_offset d n i hi, IsSemiterm.bvar]
  exact add_lt_add_left hi _

/-- Slot i receives the value of the argument. Old variables start at d. -/
def slots (d : ℕ) (i n : V) := ^#i ∷ offset d n

theorem slots_typed (d : ℕ) {i n : V} (hi : i < n + ↑d) :
    IsSemitermVec L (n+1) (n + ↑d) (slots d i n) :=
  IsSemitermVec.cons_iff.mpr ⟨IsSemiterm.bvar.mpr hi, offset_typed d n⟩

theorem offset_val {n m : ℕ} (d : ℕ) (f : Fin n → Fin m)
    (h : ∀ j, (f j).val = j.val + d) :
    offset d (n : V) = SemitermVec.val
      (fun j => (Bootstrapping.Semiterm.bvar (f j) : Bootstrapping.Semiterm V L m)) := by
  apply nth_ext (by simp)
  intro i hi
  rw [len_offset] at hi
  obtain ⟨j, rfl⟩ := eq_nat_of_lt_nat hi
  have hj : j < n := by exact_mod_cast hi
  rw [nth_offset _ _ _ hi, SemitermVec.val_nth_eq
    (fun j => (Bootstrapping.Semiterm.bvar (f j) : Bootstrapping.Semiterm V L m)) ⟨j, hj⟩]
  simp [h]

end Cardinals.Triples.UniformOmega
end
