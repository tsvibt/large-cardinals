module

public import Cardinals.Triples.CutTruthEquality

/-!
# Truth after identifying numerically equal names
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

namespace Congruent

variable {I : Interpretation M}

theorem shift (h : I.rel r x y)
    (same : ∀ i, I.rel r (getVar i a) (getVar i b)) :
    ∀ i, I.rel r (getVar i ⟪x,a⟫) (getVar i ⟪y,b⟫) := by
  intro i
  cases i with
  | zero => simpa [getVar,Bounded.Store.tail] using h
  | succ i =>
    simp only [getVar,Bounded.Store.tail,pi₂_pair]
    exact same i

theorem descend (c : Congruent I r) (d : ℒₒᵣ-predicate I.named)
    (ar : ℒₒᵣ-relation₃ I.rel) (f : Form M) (a b : M)
    (same : ∀ i, I.rel r (getVar i a) (getVar i b)) :
    f.truth I a ↔ f.truth (I.reduced r) b := by
  induction f generalizing a b with
  | atom i j k =>
    exact ⟨c.subst (same j) (same k) i,c.subst (c.symm (same j)) (c.symm (same k)) i⟩
  | neg f ih => exact not_congr (ih a b same)
  | conj f q ih jh => exact and_congr (ih a b same) (jh a b same)
  | ex f ih =>
    constructor
    · rintro ⟨x,hx,yes⟩
      obtain ⟨y,hy,xy⟩ := c.represent d ar hx
      exact ⟨y,hy,(ih _ _ (shift xy same)).mp yes⟩
    rintro ⟨y,hy,yes⟩
    exact ⟨y,hy.1,(ih _ _ (shift (c.refl y) same)).mpr yes⟩

end Congruent

/-- Ordinary equality on the actual domain, with both signs for every
subformula and every assignment. The original history is unchanged. -/
theorem equality_in_model (model : M↓[ℒₒᵣ] ⊧ F) (R : M → M → M → Prop)
    (ar : ℒₒᵣ-relation₃ R) (eq : ∀ x y, R r x y ↔ x = y)
    (f : Form M) (d : ℕ) (wf : f.scopedAt d) :
    ∃ (B : Book M) (g : M) (I : Interpretation M), Selected B g R ar f d ∧
      I = (B.interpret g (Book.start g) R).reduced r ∧
      (ℒₒᵣ-predicate I.named) ∧ (ℒₒᵣ-relation₃ I.rel) ∧ I.named 0 ∧
      (∀ x y, I.named x → I.named y → (I.rel r x y ↔ x = y)) ∧
      ∀ q k, Form.Part f d q k →
        ∃ i j, B.row i = ⟨q.test R ar,k⟩ ∧ B.row j = ⟨(q.test R ar).reject,k⟩ ∧
          ∀ e, (B.Chosen g (Book.start g) ⟪i,e⟫ ↔ q.truth I e) ∧
            (B.Chosen g (Book.start g) ⟪j,e⟫ ↔ ¬q.truth I e) := by
  obtain ⟨B,g,sel⟩ := selected_in_model model R ar f d wf
  let J := B.interpret g (Book.start g) R
  have c := B.congruent g (Book.start g) R eq
  refine ⟨B,g,J.reduced r,sel,rfl,J.reduced_def r sel.named sel.rel,sel.rel,
    ⟨sel.inhabited,?_⟩,fun _ _ => c.equality,?_⟩
  · intro y lt
    exact (lt.not_ge zero_le).elim
  intro q k sub
  obtain ⟨i,j,hi,hj,read⟩ := sel.truth q k sub
  refine ⟨i,j,hi,hj,?_⟩
  intro e
  have both := c.descend sel.named sel.rel q e e (fun _ => c.refl _)
  exact ⟨(read e).1.trans both,(read e).2.trans (not_congr both)⟩

end Cardinals.Triples.Selection.CutTruth
end
