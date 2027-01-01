module

public import Cardinals.Triples.ConstructGuard

/-! Reading partial truth at an internal numeral through a transitive class. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 3000000

namespace InnerClub
open Cardinals.Omega

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {C : V → Prop} [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭] (c : InnerClub C)

local notation "Small" => translation.Model (World C)
local notation "Big" => translation.Model V

open scoped Cardinals.Triples.Internal

def inclusion : Small ↪ₛ[ℒₒᵣ] Big where
  toFun := c.liftNumber
  func' := by
    intro k f v
    cases f with
    | zero => exact c.lift_zero
    | one => exact c.lift_one
    | add => exact c.lift_add _ _
    | mul => exact c.lift_mul _ _
  rel' := by
    intro k r v
    cases r with
    | eq => exact congrArg c.liftNumber
    | lt => exact fun h => h
  toFun_inj := c.lift_inj
  rel_inv' := by
    intro k r v
    cases r with
    | eq => exact fun h => c.lift_inj h
    | lt => exact fun h => h

instance : ℬ[<, ℒₒᵣ].IsInitial c.inclusion where
  operator_iff := by
    intro r hr x y
    obtain rfl := Set.mem_singleton_iff.mp hr
    exact Iff.rfl
  initial := by
    intro r hr x y h
    exact c.lift_surj y

theorem upward (φ : Reflection.Predicate) (x : Small) (h : Reflection.Holds φ x) :
    Reflection.Holds φ (c.liftNumber x) := by
  have hv : c.inclusion ∘ ![x] = ![c.liftNumber x] := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    rfl
  have t := Bounding.sigmaOne_upward_absolute c.inclusion φ ![x] h
  rw [hv] at t
  exact t

end InnerClub
end Cardinals.Triples.Construct

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B M h D N T U X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Restriction

open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection Cardinals.Omega
open scoped Cardinals.Triples.Internal

variable {P : V → Prop} {G H S : V → V → V → Prop} {K : Interior P s a d b}
variable [K.Sets↓[ℒₛₑₜ] ⊧* 𝗭] [K.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]
variable {C : K.Sets → Prop} [Nonempty (Construct.World C)] [(Construct.World C)↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Pass the same numerical input through both inclusions. The fixed
partial truth predicate is standard, its argument need not be. -/
theorem readback (A : ArithmeticModel M s b P S) (R : K.Interpretation B G)
    (c : Construct.InnerClub C) (dd : ℒₒᵣ-predicate (domain K.presentation C))
    (inner : Truth N (interp P 1) H (domain K.presentation C))
    (small : n ≤ s) (nb : N ≤ B) (bd : application assertion n+0 ≤ N)
    (yes : H (application assertion n) 0 0) :
    Reflection.Holds syntaxTests.partialTrue n := by
  rw [application,Reflection.wrap] at bd yes
  have f := (numCode_closed n).isSemiformula
  have g : IsSemiformula ℒₛₑₜ (1 : V) ⌜assertion⌝ := by simp
  have cost : qqAnd (numCode n) ⌜assertion⌝+(0+1) ≤ N := bindBudget bd (by simp)
  have form : IsSemiformula ℒₛₑₜ (0+1 : V) (qqAnd (numCode n) ⌜assertion⌝) := by simp [f,g]
  rw [inner.exs _ _ _ bd form,zero_add] at yes
  rw [zero_add] at cost
  obtain ⟨x,hx,hit⟩ := yes
  rw [inner.conj _ _ _ _ cost f g] at hit
  have bn : numCode n+1 ≤ N := subBudget cost (by simp)
  have num := numeral K.presentation c dd R.truth inner hx bn (bn.trans nb) hit.1
  have eq := K.presentation.obj_eq (hx := hx.choose) (hy := K.usable A small) |>.mpr
    ((R.denotes A small (bn.trans nb) hx.choose 0).mp num)
  let u := (restrict K.presentation C).obj x hx
  have e : u.val = K.presentation.obj n (K.usable A small) := eq
  have mem : u.val ∈ (ω : K.Sets) := by
    rw [e]
    exact (K.numeric _).mp (A.value_mem small)
  let v : translation.Model (Construct.World C) := ⟨u,(dom_iff _).mpr ((c.numeric u).mp mem)⟩
  have t := inner.read_standard assertion (one (restrict K.presentation C) hx 0)
    (by rw [Nat.cast_one]; exact subBudget cost (by simp))
  rw [Nat.cast_one] at t
  have ar := DirectTranslation.Model.evalb_singleton_translate_iff
    (π := translation) (φ := syntaxTests.partialTrue.val) (x := v)
  rw [Triples.Internal.same] at ar
  have up := K.upward syntaxTests.partialTrue (c.liftNumber v)
    (c.upward syntaxTests.partialTrue v (ar.mp (t.mp hit.2)))
  have same : K.liftNumber (c.liftNumber v) = A.input n small :=
    (Omega.Internal.eq_iff_val _ _).mpr (congrArg Subtype.val e)
  rw [same,A.input_eq small] at up
  obtain ⟨_,_,wide⟩ := A.exists_along
  exact A.readback (A.traces_of_sections wide (A.sections wide) syntaxTests.partialTrue) n up

end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
