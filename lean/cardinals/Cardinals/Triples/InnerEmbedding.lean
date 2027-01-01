module

public import Cardinals.Triples.InnerOperations

/-!
# The initial embedding between the two interpretations of arithmetic
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Interior

open FFL.FirstOrder.SetTheory Cardinals.Omega
variable {P : V → Prop} (K : Interior P s a d b)
variable [K.Sets↓[ℒₛₑₜ] ⊧* 𝗭] [K.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]
local notation "Outer" => K.system.world.Sets

open scoped Cardinals.Triples.Internal
local notation "Small" => translation.Model K.Sets
local notation "Big" => translation.Model Outer

def liftNumber (x : Small) : Big :=
  ⟨x.val.val,(dom_iff _).mpr ((K.numeric _).mpr ((dom_iff _).mp x.dom))⟩

theorem lift_inj : Function.Injective K.liftNumber := by
  intro x y e
  exact (Omega.Internal.eq_iff_val _ _).mpr (Subtype.ext ((Omega.Internal.eq_iff_val _ _).mp e))

theorem lift_surj : Function.Surjective K.liftNumber := by
  intro x
  have h := (dom_iff _).mp x.dom
  rw [← K.val_omega] at h
  let u : K.Sets := ⟨x.val,K.transitive (ω : K.Sets).property h⟩
  exact ⟨⟨u,(dom_iff _).mpr h⟩,(Omega.Internal.eq_iff_val _ _).mpr rfl⟩

theorem lift_zero : K.liftNumber 0 = 0 := by
  apply (Omega.Internal.eq_iff_val _ _).mpr
  change (0 : Small).val.val = _
  rw [Omega.Internal.val_zero,Omega.Internal.val_zero,K.val_zero]

theorem lift_one : K.liftNumber 1 = 1 := by
  apply (Omega.Internal.eq_iff_val _ _).mpr
  change (1 : Small).val.val = _
  rw [Omega.Internal.val_one,Omega.Internal.val_one]
  change (SetTheory.succ (0 : K.Sets)).val = SetTheory.succ (0 : Outer)
  rw [K.val_succ,K.val_zero]

theorem lift_add (x y : Small) : K.liftNumber (x+y) = K.liftNumber x + K.liftNumber y := by
  apply (Omega.Internal.eq_iff_val _ _).mpr
  change (x+y).val.val = _
  rw [Omega.Internal.val_add,Omega.Internal.val_add]
  exact K.val_plus ((dom_iff _).mp x.dom) ((dom_iff _).mp y.dom)

theorem lift_mul (x y : Small) : K.liftNumber (x*y) = K.liftNumber x * K.liftNumber y := by
  apply (Omega.Internal.eq_iff_val _ _).mpr
  change (x*y).val.val = _
  rw [Omega.Internal.val_mul,Omega.Internal.val_mul]
  exact K.val_times ((dom_iff _).mp x.dom) ((dom_iff _).mp y.dom)

def inclusion : Small ↪ₛ[ℒₒᵣ] Big where
  toFun := K.liftNumber
  func' := by
    intro k f v
    cases f with
    | zero => exact K.lift_zero
    | one => exact K.lift_one
    | add => exact K.lift_add _ _
    | mul => exact K.lift_mul _ _
  rel' := by
    intro k r v
    cases r with
    | eq => exact congrArg K.liftNumber
    | lt => exact fun h => h
  toFun_inj := K.lift_inj
  rel_inv' := by
    intro k r v
    cases r with
    | eq => exact fun h => K.lift_inj h
    | lt => exact fun h => h

instance : ℬ[<, ℒₒᵣ].IsInitial K.inclusion where
  operator_iff := by
    intro r hr x y
    obtain rfl := Set.mem_singleton_iff.mp hr
    exact Iff.rfl
  initial := by
    intro r hr x y h
    exact K.lift_surj y

theorem upward (φ : Reflection.Predicate) (x : Small) (h : Reflection.Holds φ x) :
    Reflection.Holds φ (K.liftNumber x) := by
  have hv : K.inclusion ∘ ![x] = ![K.liftNumber x] := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    rfl
  have t := Bounding.sigmaOne_upward_absolute K.inclusion φ ![x] h
  rw [hv] at t
  exact t

end Profile.Bottom.Interior

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
