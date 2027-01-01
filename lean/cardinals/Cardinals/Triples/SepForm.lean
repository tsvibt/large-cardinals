module

public import Cardinals.Triples.SepTable

/-!
# Preservation of internal well-formedness, including nonstandard depth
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

namespace Profile.Matrix



def Interpreted (E : V → V → Prop) (r x y : V) :=
  (r = 0 ∧ Related E x y) ∨ (r = 1 ∧ Member E x y)

open TemplateOps
namespace Templates

variable (K : Templates V)

theorem atom_reads (hr : (ℒₛₑₜ).IsRel k r) (n v : V) :
    Reads n (K.atom n r v) (fun E I => Interpreted E r (addrVal n I v.[0]) (addrVal n I v.[1])) := by
  rcases (Selection.Names.rels hr).2 with rfl | rfl
  · simpa [atom,mux,Interpreted,addrVal] using K.re n (position n v.[0]) (position n v.[1])
  simpa [atom,mux,Interpreted,addrVal] using K.rm n (position n v.[0]) (position n v.[1])

theorem all_form (sf : IsSemiformula ℒₛₑₜ (n+1) u) :
    IsSemiformula ℒₛₑₜ n (K.guardAll n u) := by
  have h := IsSemiformula.or.mpr ⟨(K.rg (n+1)).negative.1,sf⟩
  simpa [guardAll] using h

theorem ex_form (sf : IsSemiformula ℒₛₑₜ (n+1) u) :
    IsSemiformula ℒₛₑₜ n (K.guardEx n u) := by
  have h := IsSemiformula.and.mpr ⟨(K.rg (n+1)).1,sf⟩
  simpa [guardEx] using h

variable {K}

theorem Built.at_code (tab : K.Built N (N+1) T) (sf : IsSemiformula ℒₛₑₜ n c)
    (bd : c+n ≤ N) : lookup T c n = K.step T c n :=
  tab c (lt_succ_iff_le.mpr (le_self_add.trans bd)) n (le_add_self.trans bd) sf

end Templates

/-- Check syntax independently of the semantics of the domain guard. -/
theorem TemplateOps.Built.preserves {K : TemplateOps V} (tab : K.Built N (N+1) T)
    (atom : ∀ {k r}, (ℒₛₑₜ).IsRel k r → ∀ n v, IsSemiformula ℒₛₑₜ n (K.atom n r v))
    (guard : ∀ n, IsSemiformula ℒₛₑₜ (n+1) (K.good (n+1)))
    (sf : IsSemiformula ℒₛₑₜ n c)
    (bd : c+n ≤ N) : IsSemiformula ℒₛₑₜ n (lookup T c n) := by
  let Q := fun u : V => ∀ m, IsSemiformula ℒₛₑₜ m u → u+m ≤ N →
    IsSemiformula ℒₛₑₜ m (lookup T u m)
  have d : ℒₒᵣ-predicate Q := by
    have := sf_def (M := V) ℒₛₑₜ
    unfold Q
    definability
  refine Selection.strong d ?_ c n sf bd
  intro q ih m hq h
  rw [tab.at_code hq h]
  rcases IsSemiformula.case_iff.mp hq with
    (⟨k,r,v,hr,_,rfl⟩ | ⟨k,r,v,hr,_,rfl⟩ | rfl | rfl |
     ⟨u,v,hu,hv,rfl⟩ | ⟨u,v,hu,hv,rfl⟩ | ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
  · rw [step_rel]; exact atom hr m v
  · rw [step_nrel]; exact equiv_form (atom hr m v) (by simp)
  · simp
  · simp
  · rw [step_and]
    exact IsSemiformula.and.mpr ⟨ih u (by simp) _ hu (subBudget h (by simp)),
      ih v (by simp) _ hv (subBudget h (by simp))⟩
  · rw [step_or]
    exact IsSemiformula.or.mpr ⟨ih u (by simp) _ hu (subBudget h (by simp)),
      ih v (by simp) _ hv (subBudget h (by simp))⟩
  · rw [step_all]
    exact IsSemiformula.all.mpr (IsSemiformula.or.mpr ⟨equiv_form (guard m) (by simp),ih u (by simp) _ hu (bindBudget h (by simp))⟩)
  rw [step_ex]
  exact IsSemiformula.exs.mpr (IsSemiformula.and.mpr ⟨guard m,ih u (by simp) _ hu (bindBudget h (by simp))⟩)

namespace Templates

theorem Built.form {K : Templates V} (tab : K.Built N (N+1) T) (sf : IsSemiformula ℒₛₑₜ n c)
    (bd : c+n ≤ N) : IsSemiformula ℒₛₑₜ n (lookup T c n) :=
  tab.preserves (fun hr m v => (K.atom_reads hr m v).1) (fun m => (K.rg (m+1)).1) sf bd

end Templates

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
