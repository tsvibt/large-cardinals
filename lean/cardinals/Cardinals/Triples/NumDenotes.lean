module

public import Cardinals.Triples.NumAddress

/-!
# All internally coded numerals through the requested segment denote their own names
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

namespace ArithmeticModel

include A

theorem unroll (hx : Good (interp P 1) x) (bd : numCode (n+1)+1 ≤ N) (I : V) :
    S (numCode (n+1)) 1 (prepend x I) ↔
    ∃ y, ∃ hy : Good (interp P 1) y, S (numCode n) 1 (prepend y I) ∧
      ∀ z : A.system.world.Sets, z ∈ A.system.world.obj x hx ↔
        z = A.system.world.obj y hy ∨ z ∈ A.system.world.obj y hy := by
  rw [numCode_succ,Reflection.wrap] at bd ⊢
  have f := (numCode_closed n).isSemiformula
  have g : IsSemiformula ℒₛₑₜ (1+1 : V) ⌜increment⌝ := by
    simpa [← one_add_one_eq_two] using Sentence.quote_isSemiformula (V := V) increment
  have h := raiseForm f (show (1 : V) ≤ 1+1 from le_self_add)
  have b : qqAnd (numCode n) ⌜increment⌝+(1+1) ≤ N := bindBudget bd (by simp)
  rw [A.model.truth.exs _ _ _ bd (IsSemiformula.and.mpr ⟨h,g⟩)]
  refine exists_congr fun y => ?_
  rw [A.model.truth.conj _ _ _ _ b h g,← padding A.model.truth f le_self_add
    (subBudget b (by simp)) (drop_second x y I)]
  constructor
  · rintro ⟨hy,d,step⟩
    exact ⟨hy,d,(A.step_test hx hy (subBudget b (by simp)) I).mp step⟩
  rintro ⟨hy,d,step⟩
  exact ⟨hy,d,(A.step_test hx hy (subBudget b (by simp)) I).mpr step⟩

theorem denotes (small : n ≤ s) (bd : numCode n+1 ≤ N) (hx : Good (interp P 1) x) (I : V) :
    S (numCode n) 1 (prepend x I) ↔ Related (interp P 1) x n := by
  let Q := fun i : V => i ≤ s → numCode i+1 ≤ N → ∀ u, Good (interp P 1) u →
    (S (numCode i) 1 (prepend u I) ↔ Related (interp P 1) u i)
  have d : ℒₒᵣ-predicate Q := by
    have := A.model.truth.defined
    have := good_def A.model.arithmetic
    have := related_def A.model.arithmetic
    have : ℒₒᵣ-function₁[V] numCode :=
      FFL.FirstOrder.Defined.to_definable ⟨numCode_defined.df⟩
    unfold Q
    definability
  refine Descent.induction d (fun _ b _ h => A.zero_test h b I) ?_ n small bd x hx
  intro i ih si bi u hu
  have hi := (lt_add_one i).le.trans si
  have b : numCode i+1 ≤ N := subBudget bi (by rw [numCode_succ,Reflection.wrap]; exact lt_trans (show numCode i < qqAnd (numCode i) ⌜increment⌝ by simp) (by simp))
  have step := A.system.is_succ (A.listed hi) (A.listed si) (A.consecutive si)
  rw [A.unroll hu bi,← A.system.world.obj_eq (hx := hu) (hy := A.usable si)]
  constructor
  · rintro ⟨y,hy,dy,eq⟩
    have same := A.system.world.obj_eq (hx := hy) (hy := A.usable hi) |>.mpr ((ih hi b y hy).mp dy)
    rw [same] at eq
    exact (A.system.world.extensionality _ _).mpr fun z => (eq z).trans (step z).symm
  intro eq
  refine ⟨i,A.usable hi,(ih hi b i (A.usable hi)).mpr (A.system.world.refl _),?_⟩
  rw [eq]
  exact step

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
