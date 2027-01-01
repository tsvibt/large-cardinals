module

public import Cardinals.Triples.CutTruthLast

/-!
# Every selected name has a successor although every trial cut ends
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.CutTruth
open Language IsMapping Code Code.Internal Bounded.Store.GroundCode

set_option maxHeartbeats 3500000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w a b x y i j k n r h l z p q e u v S T U W X Y Z : M}

namespace Successors

def rel (_ x y : M) := y = x+1

theorem ar : ℒₒᵣ-relation₃[M] rel := by
  unfold rel
  definability

def stepForm : Form M := .ex (.atom 0 1 0)

def total : Form M := .neg (.ex (.neg stepForm))

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem scope : (total (M := M)).scopedAt 0 := by
  simp [total,stepForm,Form.scopedAt]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem occurs : Form.Part (total (M := M)) 0 stepForm 1 :=
  .neg (.ex (.neg (.self _ _)))

/-- The ordinary structure at any one column fails the very same sentence. -/
theorem cut_fails (cap : Space h l w S) :
    ¬total.truth (⟨here w S,rel⟩ : Interpretation M) 0 := by
  obtain ⟨n,hn,miss⟩ := last_value cap
  intro yes
  apply yes
  refine ⟨n,hn,?_⟩
  rintro ⟨y,hy,hit⟩
  have eq : y = n+1 := by simpa [Form.truth,rel,getVar,Bounded.Store.tail] using hit
  subst y
  exact miss hy

variable {B : Book M} {g : M}

/-- Rejection would survive one more edge. But that edge already
makes the numerical successor available. -/
theorem step_truth (sel : Selected B g rel ar total 0)
    (x : M) (named : (B.interpret g (Book.start g) rel).named x) :
    stepForm.truth (B.interpret g (Book.start g) rel) ⟪x,0⟫ := by
  by_contra bad
  obtain ⟨_,j,_,row,dec⟩ := sel.truth _ _ occurs
  have no := (dec ⟪x,0⟫).2.mpr bad
  let P := (stepForm (M := M)).test rel ar
  obtain ⟨w,S,a,cap,read⟩ := sel.common (den g x + ⟪j,x,0⟫ + 1) (P.rank+1) (0+1)
  have present := (B.declares_iff g sel.guard (a := a) (w := w) (S := S) (z := x)).mp
    ((B.holds_at _ _ _ _).mpr (read (den g x) (le_self_add.trans_lt (lt_add_one _)) named))
  have neg := (B.read (a := a) (w := w) (S := S) (e := ⟪x,0⟫) row).mp
    ((B.holds_at _ _ _ _).mpr (read ⟪j,x,0⟫ (le_add_self.trans_lt (lt_add_one _)) no))
  obtain ⟨hi,t,av,W,path⟩ := space_iff.mp cap
  have moved := P.reject.pass t av path.edge hi neg
  have pos : 0 < π₁ w := (lt_of_le_of_lt zero_le (lt_add_one P.rank)).trans_le hi
  have got := gains t av pos path.edge present
  have yes : P.eval w W (values 1 a ⟪x,0⟫) := by
    refine ⟨zget a x+1,got,?_⟩
    simp [Form.test,Test.literal,rel,values,getVar,Bounded.Store.tail]
  exact (P.view t).conflict (a := values 1 a ⟪x,0⟫)
    (path.edge.target.truncate hi) trivial ((P.rejects_iff t).mp moved) yes

theorem successor_in_model (model : M↓[ℒₒᵣ] ⊧ F) :
    ∃ (B : Book M) (g : M), Selected B g rel ar total 0 ∧
      (∃ i, B.row i = ⟨total.test rel ar,0⟩ ∧ B.Chosen g (Book.start g) ⟪i,0⟫) ∧
      ∀ x, (B.interpret g (Book.start g) rel).named x → ∀ k, ∃ z, k < z ∧
        (B.interpret g (Book.start g) rel).named z ∧
        (B.interpret g (Book.start g) rel).rel 0 x z := by
  obtain ⟨B,g,sel⟩ := selected_in_model model rel ar total 0 scope
  have tru : total.truth (B.interpret g (Book.start g) rel) 0 := by
    change ¬∃ x, (B.interpret g (Book.start g) rel).named x ∧
      ¬stepForm.truth (B.interpret g (Book.start g) rel) ⟪x,0⟫
    rintro ⟨x,named,bad⟩
    exact bad (step_truth sel x named)
  obtain ⟨i,_,row,_,dec⟩ := sel.truth _ _ (.self _ _)
  refine ⟨B,g,sel,⟨i,row,(dec 0).1.mpr tru⟩,?_⟩
  intro x named k
  obtain ⟨z,big,decl,hit⟩ := sel.fresh (.atom 0 1 0) 1 occurs ⟪x,0⟫
    (step_truth sel x named) k
  refine ⟨z,big,decl,?_⟩
  simpa [Form.truth,getVar,Bounded.Store.tail] using hit

end Successors

end Cardinals.Triples.Selection.CutTruth
end
