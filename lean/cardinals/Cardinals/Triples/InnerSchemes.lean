module

public import Cardinals.Triples.InnerRepresent

/-!
# Internal Separation and Replacement on the smaller quotient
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

/-- Both schemes now take set-language matrices, with no representation
premise. A single truth predicate works throughout the bound. -/
structure Interpretation (N : V) (G : V → V → V → Prop) : Prop where
  domain : ℒₒᵣ-predicate (Inside P a)
  truth : Truth N (interp P 1) G (Inside P a)
  separate : ∀ c, IsSemiformula ℒₛₑₜ 1 c → c+1 ≤ N → ∀ I (X : K.Sets),
    ∃ Y : K.Sets, ∀ y, y ∈ Y ↔ y ∈ X ∧ K.unary G c I y
  replace : ∀ c, IsSemiformula ℒₛₑₜ 2 c → c+2 ≤ N → ∀ I, Matrix.Allowed (Inside P a) I →
    ∀ X : K.Sets, (∀ x ∈ X, ∃! y, K.binary G c I x y) →
      ∃ Y : K.Sets, ∀ y, y ∈ Y ↔ ∃ x ∈ X, K.binary G c I x y

theorem interpret {C : Templates V} (tab : InnerTable C N T)
    (sat : Compositional B P) (big : T+(N+1) ≤ B)
    (hg : TestsOutput g) (room : CodeRoom T g k) (kb : k ≤ B)
    (sep : K.Separates k) (repl : K.Replaces k) :
    K.Interpretation N (innerSat T P a) :=
  ⟨inside_def sat a,tab.truth sat big a,
    fun _ sf bd I => sep _ (K.unary_rep tab sat big room kb sf bd I),
    fun _ sf bd _ args => repl _ (K.represents tab sat big hg room kb sf bd args)⟩

namespace Interpretation

variable {K} (A : K.Interpretation N G)
include A

theorem body (sf : IsSemiformula ℒₛₑₜ 1 t)
    (bd : t+1 ≤ N) (cost : sepCode t+0 ≤ N) (I : V) : G (sepCode t) 0 I := by
  rw [sep_eq] at cost ⊢
  have f := condition_form sf
  have g := IsSemiformula.all.mpr f
  have d : qqExs (qqAll (condition t))+(0+1) ≤ N := bindBudget cost (by simp)
  have e : qqAll (condition t)+(0+1+1) ≤ N := bindBudget d (by simp)
  apply (A.truth.all _ _ _ cost (IsSemiformula.exs.mpr g)).mpr
  intro x hx
  obtain ⟨Y,mem⟩ := A.separate t sf bd I (K.presentation.obj x hx)
  obtain ⟨y,hy,rfl⟩ := K.presentation.onto Y
  refine (A.truth.exs _ _ _ d g).mpr ⟨y,hy,(A.truth.all _ _ _ e f).mpr ?_⟩
  intro i hi
  apply (A.truth.condition_iff sf bd (bindBudget e (by simp)) i y x I).mpr
  have eq := mem (K.presentation.obj i hi)
  rwa [K.presentation.obj_mem,K.presentation.obj_mem,K.unary_obj A.truth sf bd] at eq

theorem image (sf : IsSemiformula ℒₛₑₜ 2 t) (bd : t+2 ≤ N)
    (ok : Matrix.Allowed (Inside P a) I) (fn : IsFunction (interp P 1) G t I (Inside P a))
    (hx : Inside P a X) : HasImage (interp P 1) G t I X (Inside P a) := by
  have total (u : K.Sets) : ∃! v, K.binary G t I u v := by
    obtain ⟨x,hx,rfl⟩ := K.presentation.onto u
    obtain ⟨y,hy,h,unique⟩ := fn x hx
    refine ⟨K.presentation.obj y hy,(K.binary_obj A.truth sf bd I hx hy).mpr h,?_⟩
    intro v hit
    obtain ⟨z,hz,rfl⟩ := K.presentation.onto v
    exact K.presentation.obj_eq.mpr (unique z hz ((K.binary_obj A.truth sf bd I hx hz).mp hit))
  obtain ⟨Y,mem⟩ := A.replace _ sf bd I ok (K.presentation.obj X hx) (fun u _ => total u)
  obtain ⟨y,hy,rfl⟩ := K.presentation.onto Y
  refine ⟨y,hy,fun z hz => ?_⟩
  rw [← K.presentation.obj_mem (hx := hz) (hy := hy),mem]
  constructor
  · rintro ⟨u,hu,hit⟩
    obtain ⟨x,h,rfl⟩ := K.presentation.onto u
    exact ⟨x,h,K.presentation.obj_mem.mp hu,(K.binary_obj A.truth sf bd I h hz).mp hit⟩
  rintro ⟨x,h,hu,hit⟩
  exact ⟨K.presentation.obj x h,K.presentation.obj_mem.mpr hu,
    (K.binary_obj A.truth sf bd I h hz).mpr hit⟩

theorem replacement (sf : IsSemiformula ℒₛₑₜ 2 t) (cost : EnoughFor t N)
    (ok : Matrix.Allowed (Inside P a) I) : G (replCode t) 0 I := by
  obtain ⟨bd,f,d,u,r,_⟩ := cost
  rw [A.truth.replacement_iff sf bd f d u r]
  exact fun fn _ hx => A.image sf bd ok fn hx

end Interpretation

end Profile.Bottom.Interior

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
