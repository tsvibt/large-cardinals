module

public import Cardinals.Triples.AssignmentCut
public import Foundation.FirstOrder.Arithmetic.Definability.Absoluteness

/-!
# The initial arithmetic embedding given by internal numerals

The target is the same ω-interpretation used to state reflection.
The initiality instance lets us use bounded and Δ₁ absoluteness.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

namespace Names.Presents
variable {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] (s : D.Presents R V) (a : D.Reads A R)
    [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

open Cardinals.Omega
open scoped Cardinals.Triples.Internal
local notation "N" => translation.Model V

def image (s : D.Presents R V) (a : D.Reads A R) (n : M) : N :=
  ⟨s.number a n,(dom_iff _).mpr (s.number_mem a n)⟩

theorem image_injective : Function.Injective (s.image a) := by
  intro m n h
  exact s.number_injective a ((Omega.Internal.eq_iff_val _ _).mp h)

theorem image_lt (m n : M) : s.image a m < s.image a n ↔ m < n := s.number_lt a m n

theorem image_le (m n : M) : s.image a m ≤ s.image a n ↔ m ≤ n := by
  rw [← not_lt,← not_lt,s.image_lt]

theorem image_zero : s.image a 0 = 0 :=
  (Omega.Internal.eq_iff_val _ _).mpr ((s.number_zero a).trans Omega.Internal.val_zero.symm)

theorem image_one : s.image a 1 = 1 := by
  apply (Omega.Internal.eq_iff_val _ _).mpr
  change s.number a 1 = _
  rw [Omega.Internal.val_one,← zero_add (1 : M),s.number_succ,s.number_zero]
  rfl

theorem image_add (m n : M) : s.image a (m+n) = s.image a m + s.image a n :=
  (Omega.Internal.eq_iff_val _ _).mpr ((s.number_add a m n).trans (Omega.Internal.val_add (s.image a m) (s.image a n)).symm)

theorem image_mul (m n : M) : s.image a (m*n) = s.image a m * s.image a n :=
  (Omega.Internal.eq_iff_val _ _).mpr ((s.number_mul a m n).trans (Omega.Internal.val_mul (s.image a m) (s.image a n)).symm)

theorem initial {b : N} {n : M} (hb : b ≤ s.image a n) : ∃ m, s.image a m = b := by
  rcases hb.eq_or_lt with rfl | lt
  · exact ⟨_,rfl⟩
  obtain ⟨m,_,hm⟩ := (s.members a n b.val).mp ((Omega.Internal.lt_iff _ _).mp lt)
  exact ⟨m,(Omega.Internal.eq_iff_val _ _).mpr hm.symm⟩

def embedding (s : D.Presents R V) (a : D.Reads A R) : M ↪ₛ[ℒₒᵣ] N where
  toFun := s.image a
  func' := by
    intro k f v
    cases f with
    | zero => exact s.image_zero a
    | one => exact s.image_one a
    | add => exact s.image_add a _ _
    | mul => exact s.image_mul a _ _
  rel' := by
    intro k r v
    cases r with
    | eq => exact congrArg (s.image a)
    | lt => exact (s.image_lt a _ _).mpr
  toFun_inj := s.image_injective a
  rel_inv' := by
    intro k r v
    cases r with
    | eq => exact fun h => s.image_injective a h
    | lt => exact (s.image_lt a _ _).mp

@[simp] theorem embedding_apply (m : M) : s.embedding a m = s.image a m := rfl

instance : ℬ[<, ℒₒᵣ].IsInitial (s.embedding a) where
  operator_iff := by
    intro r hr x y
    obtain rfl := Set.mem_singleton_iff.mp hr
    simp [s.image_lt]
  initial := by
    intro r hr n b h
    obtain rfl := Set.mem_singleton_iff.mp hr
    have hb : b < s.image a n := by simpa using h
    exact s.initial a hb.le

end Names.Presents

end Cardinals.Triples.Selection
end
