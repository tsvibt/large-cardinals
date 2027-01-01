module

public import Cardinals.Triples.ClauseTransitivity

/-!
# The truth condition for a transitive set containing two names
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

variable {P : V → Prop}

theorem enclose_form : IsSemiformula ℒₛₑₜ (2+1 : V) encloseBody := by
  have h2 := lt_add_one (2 : V)
  have h1 := (by norm_num : (1 : V) < 2).trans h2
  have h0 := _root_.zero_lt_one.trans h1
  have h := trans_form (h2.trans ((lt_add_one _).trans (lt_add_one _)))
  exact IsSemiformula.and.mpr ⟨edge_form h1 h0,IsSemiformula.and.mpr
    ⟨edge_form h2 h0,by simpa using h⟩⟩

theorem Compositional.enclose_body (sat : Compositional N P)
    (bd : encloseBody+(2+1) ≤ N) (x y z : V) :
    P ⟪encloseBody,2+1,prepend z (prepend x (prepend y 0))⟫ ↔ HoldsBoth P x y z := by
  have h2 := lt_add_one (2 : V)
  have h1 := (by norm_num : (1 : V) < 2).trans h2
  have h0 := _root_.zero_lt_one.trans h1
  have h := h2.trans ((lt_add_one _).trans (lt_add_one _))
  have sf := trans_form h
  have one : IsSemiformula ℒₛₑₜ (2+1+1 : V) (qqAll transBody) := by simpa using sf
  have two : IsSemiformula ℒₛₑₜ (2+1 : V) (qqAll (qqAll transBody)) := by simpa using sf
  have r : qqAnd (edgeAt 2 0) (qqAll (qqAll transBody))+(2+1) ≤ N :=
    subBudget bd (by simp [encloseBody])
  have b : qqAll (qqAll transBody)+(2+1) ≤ N := subBudget r (by simp)
  have c : qqAll transBody+(2+1+1) ≤ N := bindBudget b (by simp)
  unfold encloseBody at bd ⊢
  rw [sat.booleans.conj _ _ _ _ bd (edge_form h1 h0)
      (IsSemiformula.and.mpr ⟨edge_form h2 h0,two⟩),
    sat.booleans.conj _ _ _ _ r (edge_form h2 h0) two,
    sat.edge h1 h0 (subBudget bd (by simp)),sat.edge h2 h0 (subBudget r (by simp)),
    addr2,addr1,hd_addr,sat.quantifiers.all _ _ _ b one]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => ?_))
  rw [sat.quantifiers.all _ _ _ c sf]
  exact forall_congr' fun j => sat.trans_body h (bindBudget c (by simp)) _ _ _ _

theorem Compositional.enclose_iff (sat : Compositional N P)
    (bd : encloseCode+2 ≤ N) (x y : V) :
    P ⟪encloseCode,2,prepend x (prepend y 0)⟫ ↔ ∃ z, HoldsBoth P x y z := by
  refine (sat.quantifiers.exs _ _ _ bd enclose_form).trans ?_
  exact exists_congr fun z => sat.enclose_body (bindBudget bd (by simp [encloseCode])) _ _ _

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
