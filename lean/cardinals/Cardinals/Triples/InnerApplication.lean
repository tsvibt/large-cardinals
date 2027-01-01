module

public import Cardinals.Triples.InnerNumerals
public import Cardinals.Triples.InnerEmbedding

/-!
# The fixed set assertion at any reserved numeral in the inner interpretation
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

open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable {P : V → Prop} {G : V → V → V → Prop} {t g : V}
variable (K : Interior P s a d b)

variable {K} (R : K.Interpretation N G)
variable {M : V} {S : V → V → V → Prop} (A : ArithmeticModel M s b P S)

namespace Interpretation
include R A

theorem applied (φ : SetTheorySemisentence 1) (small : n ≤ s)
    (bd : application φ n+0 ≤ N) (I : V) (yes : G (application φ n) 0 I) :
    K.Sets ⊧/![K.presentation.obj n (K.usable A small)] φ := by
  rw [application,Reflection.wrap] at bd yes
  have f := (numCode_closed n).isSemiformula
  have g : IsSemiformula ℒₛₑₜ (1 : V) ⌜φ⌝ := by simp
  have b : qqAnd (numCode n) ⌜φ⌝+(0+1) ≤ N := bindBudget bd (by simp)
  have form : IsSemiformula ℒₛₑₜ (0+1 : V) (qqAnd (numCode n) ⌜φ⌝) := by simp [f,g]
  rw [R.truth.exs _ _ _ bd form,zero_add] at yes
  rw [zero_add] at b
  obtain ⟨x,hx,hit⟩ := yes
  have t := R.truth.read_standard φ (K.one hx I)
    (by rw [Nat.cast_one]; exact subBudget b (by simp))
  rw [Nat.cast_one] at t
  rw [R.truth.conj _ _ _ _ b f g,R.denotes A small (subBudget b (by simp)) hx,t] at hit
  rw [← K.presentation.obj_eq (hx := hx) (hy := K.usable A small)] at hit
  rw [← hit.1]
  exact hit.2

open Cardinals.Omega
open scoped Cardinals.Triples.Internal

/-- Read the inner assertion in its own arithmetic, then move the
Σ₁ truth to the ambient arithmetic before using the trial traces. -/
theorem ambient_truth [K.Sets↓[ℒₛₑₜ] ⊧* 𝗭] [K.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]
    (small : n ≤ s) (bd : application assertion n+0 ≤ N)
    (yes : G (application assertion n) 0 0) :
    Reflection.Holds syntaxTests.partialTrue (A.input n small) := by
  have hit := R.applied A assertion small bd 0 yes
  let x := K.presentation.obj n (K.usable A small)
  have mem : x ∈ (ω : K.Sets) := (K.numeric x).mp (A.value_mem small)
  let v : translation.Model K.Sets := ⟨x,(dom_iff x).mpr mem⟩
  have t := DirectTranslation.Model.evalb_singleton_translate_iff
    (π := translation) (φ := syntaxTests.partialTrue.val) (x := v)
  rw [Triples.Internal.same] at t
  exact K.upward syntaxTests.partialTrue v (t.mp hit)

end Interpretation

end Profile.Bottom.Interior

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
