module

public import Cardinals.Triples.ConstructArithmeticRec

/-! Arithmetic sentences agree between the two interpretations on ω. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 380000

namespace InnerClub
open Cardinals.Omega

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {C : V → Prop} [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭] (c : InnerClub C)

local notation "Small" => translation.Model (World C)
local notation "Big" => translation.Model V

/-- The two interpretations have precisely the same numbers, including
any numbers that do not have a standard numeral. -/
def liftNumber (x : Small) : Big :=
  ⟨x.val.val,(dom_iff _).mpr ((c.numeric _).mpr ((dom_iff _).mp x.dom))⟩

theorem lift_inj : Function.Injective c.liftNumber := by
  intro x y e
  exact (Omega.Internal.eq_iff_val _ _).mpr (Subtype.ext ((Omega.Internal.eq_iff_val _ _).mp e))

theorem lift_surj : Function.Surjective c.liftNumber := by
  intro x
  have h := (dom_iff _).mp x.dom
  rw [← c.val_omega] at h
  obtain ⟨u,hu,eq⟩ := c.mem_val.mp h
  exact ⟨⟨u,(dom_iff _).mpr hu⟩,(Omega.Internal.eq_iff_val _ _).mpr eq⟩

def numberEquiv : Small ≃ Big :=
  Equiv.ofBijective c.liftNumber ⟨c.lift_inj,c.lift_surj⟩

section
open scoped Cardinals.Triples.Internal

theorem lift_zero : c.liftNumber 0 = 0 := by
  apply (Omega.Internal.eq_iff_val _ _).mpr
  change (0 : Small).val.val = _
  rw [Omega.Internal.val_zero,Omega.Internal.val_zero,c.val_zero]

theorem lift_one : c.liftNumber 1 = 1 := by
  apply (Omega.Internal.eq_iff_val _ _).mpr
  change (1 : Small).val.val = _
  rw [Omega.Internal.val_one,Omega.Internal.val_one]
  change (succ (0 : World C)).val = succ (0 : V)
  rw [c.val_succ,c.val_zero]

theorem lift_add (x y : Small) : c.liftNumber (x+y) = c.liftNumber x + c.liftNumber y := by
  apply (Omega.Internal.eq_iff_val _ _).mpr
  change (x+y).val.val = _
  rw [Omega.Internal.val_add,Omega.Internal.val_add]
  exact c.val_plus ((dom_iff _).mp x.dom) ((dom_iff _).mp y.dom)

theorem lift_mul (x y : Small) : c.liftNumber (x*y) = c.liftNumber x * c.liftNumber y := by
  apply (Omega.Internal.eq_iff_val _ _).mpr
  change (x*y).val.val = _
  rw [Omega.Internal.val_mul,Omega.Internal.val_mul]
  exact c.val_times ((dom_iff _).mp x.dom) ((dom_iff _).mp y.dom)
end

private theorem elementary_of_arithmetic_equiv {M N : Type} [ORingStructure M] [ORingStructure N]
    (e : M ≃ N) (h₀ : e 0 = 0) (h₁ : e 1 = 1)
    (ha : ∀ x y, e (x+y) = e x + e y) (hm : ∀ x y, e (x*y) = e x * e y)
    (hl : ∀ x y, x < y ↔ e x < e y) : M ≡ₑ[ℒₒᵣ] N := by
  apply Tarski.Structure.ElementaryEquiv.of_equiv e
  · intro k R v w hv
    rw [← funext hv]
    cases R with
    | eq => exact (e.injective.eq_iff (a := v 0) (b := v 1)).symm
    | lt => exact hl (v 0) (v 1)
  intro k f v w hv
  rw [← funext hv]
  cases f with
  | zero => exact h₀
  | one => exact h₁
  | add => exact ha (v 0) (v 1)
  | mul => exact hm (v 0) (v 1)

include c

theorem arithmetic_elementary : Small ≡ₑ[ℒₒᵣ] Big := by
  rw [Cardinals.Triples.Internal.same (V := World C),Cardinals.Triples.Internal.same (V := V)]
  exact @elementary_of_arithmetic_equiv Small Big
    (Cardinals.Triples.Internal.numbers (V := World C)) (Cardinals.Triples.Internal.numbers (V := V))
    c.numberEquiv c.lift_zero c.lift_one c.lift_add c.lift_mul (fun _ _ => Iff.rfl)

theorem arithmetic_iff (σ : ArithmeticSentence) :
    ((World C)↓[ℒₛₑₜ] ⊧ translation.translate σ) ↔ (V↓[ℒₛₑₜ] ⊧ translation.translate σ) :=
  DirectTranslation.Model.translate_iff.trans
    (c.arithmetic_elementary.models.trans DirectTranslation.Model.translate_iff.symm)

end InnerClub

end Cardinals.Triples.Construct
end
