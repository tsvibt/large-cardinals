module

public import Cardinals.Triples.NumOperations
public import Cardinals.Triples.AssignmentEmbedding

/-!
# The initial arithmetic embedding for the selected quotient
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

namespace Profile.Bottom

variable {P : V → Prop} {M : V} {S : V → V → V → Prop}
open FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable (A : ArithmeticModel N s a P S)
open Cardinals.Omega
open scoped Cardinals.Triples.Internal
variable [A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]

namespace ArithmeticModel
variable (large : Large N)
local notation "OmegaQ" => translation.Model A.system.world.Sets

theorem number_injective : Function.Injective A.number := by
  intro n m eq
  have strict (i j : V) (lt : i < j) : A.number i ≠ A.number j := by
    have t := (A.number_lt i j).mpr lt
    exact fun h => mem_irrefl _ (h ▸ t)
  exact le_antisymm (le_of_not_gt fun h => strict _ _ h eq.symm)
    (le_of_not_gt fun h => strict _ _ h eq)

def image (n : V) : OmegaQ :=
  ⟨A.number n,(dom_iff _).mpr (A.number_mem n)⟩

theorem image_injective : Function.Injective (A.image) := by
  intro m n h
  exact A.number_injective ((Omega.Internal.eq_iff_val _ _).mp h)

theorem image_lt (m n : V) : A.image m < A.image n ↔ m < n := A.number_lt m n

theorem image_le (m n : V) : A.image m ≤ A.image n ↔ m ≤ n := by
  rw [← not_lt,← not_lt,A.image_lt]

theorem image_zero : A.image 0 = 0 :=
  (Omega.Internal.eq_iff_val _ _).mpr ((A.number_zero).trans Omega.Internal.val_zero.symm)

theorem image_one : A.image 1 = 1 := by
  apply (Omega.Internal.eq_iff_val _ _).mpr
  change A.number 1 = _
  rw [Omega.Internal.val_one,← congrArg A.number (zero_add (1 : V)),A.number_succ,A.number_zero]
  rfl

include large in
theorem image_add (m n : V) : A.image (m+n) = A.image m + A.image n :=
  (Omega.Internal.eq_iff_val _ _).mpr ((A.number_add large m n).trans (Omega.Internal.val_add (A.image m) (A.image n)).symm)

include large in
theorem image_mul (m n : V) : A.image (m*n) = A.image m * A.image n :=
  (Omega.Internal.eq_iff_val _ _).mpr ((A.number_mul large m n).trans (Omega.Internal.val_mul (A.image m) (A.image n)).symm)

theorem initial {b : OmegaQ} {n : V} (hb : b ≤ A.image n) : ∃ m, A.image m = b := by
  rcases hb.eq_or_lt with rfl | lt
  · exact ⟨_,rfl⟩
  obtain ⟨m,_,hm⟩ := (A.members b.val n).mp ((Omega.Internal.lt_iff _ _).mp lt)
  exact ⟨m,(Omega.Internal.eq_iff_val _ _).mpr hm.symm⟩

def embedding : V ↪ₛ[ℒₒᵣ] OmegaQ where
  toFun := A.image
  func' := by
    intro k f v
    cases f with
    | zero => exact A.image_zero
    | one => exact A.image_one
    | add => exact A.image_add large _ _
    | mul => exact A.image_mul large _ _
  rel' := by
    intro k r v
    cases r with
    | eq => exact congrArg (A.image)
    | lt => exact (A.image_lt _ _).mpr
  toFun_inj := A.image_injective
  rel_inv' := by
    intro k r v
    cases r with
    | eq => exact fun h => A.image_injective h
    | lt => exact (A.image_lt _ _).mp

@[simp] theorem embedding_apply (m : V) : A.embedding large m = A.image m := rfl

instance : ℬ[<, ℒₒᵣ].IsInitial (A.embedding large) where
  operator_iff := by
    intro r hr x y
    obtain rfl := Set.mem_singleton_iff.mp hr
    simp [A.image_lt]
  initial := by
    intro r hr n b h
    obtain rfl := Set.mem_singleton_iff.mp hr
    have hb : b < A.image n := by simpa using h
    exact A.initial hb.le

theorem input_eq (small : i ≤ s) : A.input i small = A.image i :=
  (Omega.Internal.eq_iff_val _ _).mpr (A.number_agrees small).symm

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
