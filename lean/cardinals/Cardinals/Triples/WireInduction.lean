module

public import Cardinals.Triples.WireIndex

/-!
# Projection preserves pair codes by quotient induction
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
local notation "OmegaQ" => translation.Model A.system.world.Sets
open Filter
open scoped Filter
variable {L : Filter (Page V)}


variable (wide : Along P s L)
include wide

theorem project_three (x : OmegaQ) :
    ∀ᶠ G in L, A.project G (x+1+1+1) = A.project G x+1+1+1 := by
  refine ((A.project_succ wide (x+1+1)).and
    ((A.project_succ wide (x+1)).and (A.project_succ wide x))).mono ?_
  rintro G ⟨h,k,l⟩
  rw [h,k,l]

theorem good_zero : A.GoodIndex L 0 := by
  intro x y eq
  have hx : x = 0 := le_antisymm ((le_pair_left x y).trans_eq eq) zero_le
  have hy : y = 0 := le_antisymm ((le_pair_right x y).trans_eq eq) zero_le
  subst x y
  refine ((A.project_zero wide).and (A.project_three wide 0)).mono ?_
  rintro G ⟨h,k⟩
  rw [h,Wire.code,show ⟪(0 : V),0⟫ = 0 by simp [pair]]
  simpa only [Wire.block,h,zero_add] using k

theorem good_step (n : OmegaQ) (ih : A.GoodIndex L n) : A.GoodIndex L (n+1) := by
  intro u v eq
  let x := π₁ n
  let y := π₂ n
  have orig : ⟪x,y⟫ = n := pair_unpair n
  have old := (ih x y orig).and (A.project_three wide (Wire.block n))
  have succ := (A.project_zero wide).and ((A.project_succ wide x).and (A.project_succ wide y))
  have comp := (A.project_cmp wide (x+1) y).and (A.project_cmp wide y x)
  refine ((old.and succ).and comp).mono ?_
  rintro G ⟨⟨⟨save,incr⟩,zero,sx,sy⟩,h,k⟩
  have walk := Wire.step_pair (A.project G) zero sx sy h.2.mpr k.2.mpr
    (show ⟪u,v⟫ = ⟪x,y⟫+1 by rw [orig,eq])
  rw [Wire.block_step,incr,save,Wire.code,Wire.code,walk,Wire.block_step]

theorem project_code [L.NeBot] {X : A.system.world.Sets} (t : A.Tracks L X)
    (x y : OmegaQ) : ∀ᶠ G in L,
      A.project G (Wire.code x y) = Wire.code (A.project G x) (A.project G y) :=
  A.coded_induction (A.good_coded wide t) (A.good_zero wide) (A.good_step wide) ⟪x,y⟫ x y rfl

theorem recorded_iff [L.NeBot] {X : A.system.world.Sets} (t : A.Tracks L X)
    (x y z : OmegaQ) : Wire.Recorded X x.val y.val z.val ↔ z = Wire.code x y := by
  obtain ⟨G,read,saved,cmp⟩ := ((A.read_on_page wide t x y z).and
    ((A.project_code wide t x y).and (A.project_cmp wide z (Wire.code x y)))).exists
  rw [← read,← saved,cmp.1]

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
