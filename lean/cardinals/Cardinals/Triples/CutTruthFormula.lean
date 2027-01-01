module

public import Cardinals.Triples.CutTruthWitness

/-!
# A first-order language with named parameters and binary relation symbols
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

/-- A standard finite formula. Relation symbols, names, values, and
stages of selection belong to the given model of arithmetic. Index
zero is the most recently bound variable. -/
inductive Form (M : Type*) where
  | atom : M → ℕ → ℕ → Form M
  | neg : Form M → Form M
  | conj : Form M → Form M → Form M
  | ex : Form M → Form M

def getVar (i : ℕ) (e : M) := π₁ (Bounded.Store.tail i e)

theorem getVar_def (i : ℕ) : ℒₒᵣ-function₁[M] (getVar i) := by
  have := Bounded.Store.tail_def (M := M) i
  unfold getVar
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := Bounded.Store.tail i); infer_instance

theorem get_values {d m : ℕ} (hm : m < d) (a e : M) :
    getVar m (values d a e) = zget a (getVar m e) := by
  induction d generalizing m e with
  | zero => exact (Nat.not_lt_zero _ hm).elim
  | succ d ih =>
    cases m with
    | zero => simp [getVar,Bounded.Store.tail,values]
    | succ m =>
      simp only [getVar,Bounded.Store.tail,values,pi₂_pair]
      exact ih (Nat.lt_of_succ_lt_succ hm) _

/-- The structure is on names. There is no built-in equality symbol. -/
structure Interpretation (M : Type*) where
  named : M → Prop
  rel : M → M → M → Prop

namespace Form

def scopedAt : Form M → ℕ → Prop
  | .atom _ i j, d => i < d ∧ j < d
  | .neg f, d => f.scopedAt d
  | .conj f g, d => f.scopedAt d ∧ g.scopedAt d
  | .ex f, d => f.scopedAt (d+1)

def truth (I : Interpretation M) : Form M → M → Prop
  | .atom r i j, e => I.rel r (getVar i e) (getVar j e)
  | .neg f, e => ¬f.truth I e
  | .conj f g, e => f.truth I e ∧ g.truth I e
  | .ex f, e => ∃ x, I.named x ∧ f.truth I ⟪x,e⟫

variable (R : M → M → M → Prop) (ar : ℒₒᵣ-relation₃ R)

include ar in
theorem atom_def (r : M) (i j : ℕ) :
    ℒₒᵣ-predicate[M] (fun e => R r (getVar i e) (getVar j e)) := by
  have := getVar_def (M := M) i
  have := getVar_def (M := M) j
  apply DefinableRel₃.comp (P := R)
  · infer_instance
  · apply DefinableFunction₁.comp (F := getVar i); infer_instance
  apply DefinableFunction₁.comp (F := getVar j); infer_instance

/-- Negation is the finite rejection command. Existence is a search
at the present column, with no query about the selected structure. -/
def test : Form M → Test M
  | .atom r i j => Test.literal _ (atom_def R ar r i j)
  | .neg f => (test f).reject
  | .conj f g => (test f).both (test g)
  | .ex f => (test f).someValue

end Form

end Cardinals.Triples.Selection.CutTruth
end
