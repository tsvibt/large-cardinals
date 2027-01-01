module

public import Cardinals.Triples.SelectBound

/-!
# Reflecting a common bound into the smaller region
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

variable {P : V → Prop} {t : V}

theorem Compositional.every_body (sat : Compositional N P)
    (sf : IsSemiformula ℒₛₑₜ (1+1+1+1+1) u) (bd : everyBody u+(1+1+1+1) ≤ N)
    (I X r t x : V) :
    P ⟪everyBody u,1+1+1+1,prepend x (prepend t (prepend r (prepend X I)))⟫ ↔
      (interp P 1 x X → ∃ y, (interp P 0 y t ∧ interp P 0 y r) ∧ atWitness P u I X r t x y) := by
  have ex : IsSemiformula ℒₛₑₜ (1+1+1+1) (qqExs (witnessBody u)) := by
    simpa using witness_form sf
  have b : qqExs (witnessBody u)+(1+1+1+1) ≤ N := subBudget bd (by simp [everyBody])
  have e : zget (prepend x (prepend t (prepend r (prepend X I)))) 3 = X := by
    rw [show (3 : V) = 2+1 by norm_num,tl_addr,addr2]
  unfold everyBody at bd ⊢
  rw [sat.booleans.disj _ _ _ _ bd (missing_form lt4slot thirdSlot) ex,
    sat.missing lt4slot thirdSlot (subBudget bd (by simp)),hd_addr,e,
    sat.quantifiers.exs _ _ _ b (witness_form sf),imp_iff_not_or]
  exact or_congr Iff.rfl (exists_congr fun y =>
    sat.witness_body sf (bindBudget b (by simp)) I X r t x y)

def CommonBound (P : V → Prop) (u I X r : V) :=
  ∃ t, interp P 0 t r ∧ ∀ x, interp P 1 x X →
    ∃ y, (interp P 0 y t ∧ interp P 0 y r) ∧ atWitness P u I X r t x y

theorem Compositional.common_iff (sat : Compositional N P)
    (sf : IsSemiformula ℒₛₑₜ (1+1+1+1+1) u) (bd : commonCode u+(1+1) ≤ N)
    (I X r : V) :
    P ⟪commonCode u,1+1,prepend r (prepend X I)⟫ ↔ CommonBound P u I X r := by
  have body : commonBody u+(1+1+1) ≤ N := bindBudget bd (by simp [commonCode])
  have al : qqAll (everyBody u)+(1+1+1) ≤ N := subBudget body (by simp [commonBody])
  have ok : IsSemiformula ℒₛₑₜ (1+1+1) (qqAll (everyBody u)) := by
    simpa using every_form sf
  have h1 := (lt_add_one (1 : V)).trans (lt_add_one _)
  have h0 := _root_.zero_lt_one.trans h1
  refine (sat.quantifiers.exs _ _ _ bd (common_form sf)).trans (exists_congr fun t => ?_)
  unfold commonBody at body ⊢
  rw [sat.booleans.conj _ _ _ _ body (under_form h0 h1) ok,
    sat.under h0 h1 (subBudget body (by simp)),addr1,hd_addr,
    sat.quantifiers.all _ _ _ al (every_form sf)]
  exact and_congr Iff.rfl (forall_congr' fun x =>
    sat.every_body sf (bindBudget al (by simp)) I X r t x)

def OldArgs (P : V → Prop) (a I : V) := ∀ i, interp P 0 (zget I i) a

theorem OldArgs.cons (old : OldArgs P a I) (hx : interp P 0 X a) :
    OldArgs P a (prepend X I) := by
  intro i
  rcases (zero_le (a := i)).lt_or_eq with pos | eq
  · obtain ⟨l,hl⟩ := le_iff_exists_add.mp (lt_iff_succ_le.mp pos)
    rw [zero_add,add_comm] at hl
    rw [hl,tl_addr]
    exact old l
  rw [← eq,hd_addr]
  exact hx

/-- The larger region uses the smaller marker itself as a common bound.
An internal formula can refer to both the ambient marker and this bound. -/
theorem AgreesBelow.reflect_bound (agree : AgreesBelow N P a d)
    (sat : Compositional N P) (regions : Regions P s a d)
    (sf : IsSemiformula ℒₛₑₜ (1+1+1+1+1) u) (bd : commonCode u+(1+1) ≤ N)
    (old : OldArgs P a I) (row : interp P 0 X a)
    (total : ∀ x, interp P 1 x X → ∃ y, interp P 0 y a ∧ atWitness P u I X d a x y) :
    CommonBound P u I X a := by
  have fit : fitsAt N (commonCode u) (1+1) :=
    ⟨bd,by simpa [commonCode] using common_form sf⟩
  apply (sat.common_iff sf bd I X a).mp
  apply (agree _ _ _ fit (old.cons row)).mpr
  apply (sat.common_iff sf bd I X d).mpr
  refine ⟨a,regions.between,?_⟩
  intro x hx
  obtain ⟨y,hy,hit⟩ := total x hx
  exact ⟨y,⟨hy,regions.nested y hy⟩,hit⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
