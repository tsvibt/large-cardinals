module

public import Cardinals.Triples.Lower
public import Cardinals.Triples.Descent
public import Cardinals.Triples.Reflection
public import Cardinals.Triples.Statements

/-!
# Proof-line induction and adaptive descent

The missing interpretation is isolated in Trial. The number of lines and the
largest extra axiom index may both be nonstandard. The height is fixed for the
proof, while the residual data and local transitions may depend on the line.
-/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Reflection
open Descent

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A purported proof has a definable interpretation of its lines.
Ordinary lines, including base axioms, use soundness under the earlier
lines. An extra axiom line carries its assigned block count. If false
it initializes the residual descent for that count. -/
structure Trial (c : Coding) (x : M) where
  last : M
  valid : M → Prop
  defined : ℒₒᵣ-predicate valid
  a : M
  base : M
  height : M
  edges : M
  bound : M
  reserve : base + bound ≤ height
  start : a + 4 ≤ edges
  step : ∀ j ≤ last, ((∀ i < j, valid i) → valid j) ∨
    ∃ r, 0 < r ∧ r ≤ bound ∧ (¬ valid j →
      ∃ (R : Rules a base) (l : M), edges ≤ l + (a + 2) ∧ R.active r 0 height l)
  conclusion : valid last → Holds c.partialTrue x

variable {c : Coding} {x : M}

theorem Trial.line (t : Trial c x) (j : M) (hj : j ≤ t.last)
    (past : ∀ i < j, t.valid i) : t.valid j := by
  rcases t.step j hj with step | ⟨r,pos,small,bad⟩
  · exact step past
  by_contra h
  obtain ⟨R,l,cost,active⟩ := bad h
  exact R.noStart t.reserve t.start ⟨r,l,pos,small,cost,active⟩

theorem Trial.sound (t : Trial c x) : Holds c.partialTrue x := by
  have all : ∀ j : M, ∀ i < j, i ≤ t.last → t.valid i := by
    refine Descent.induction ?_ ?_ ?_
    · have := t.defined
      definability
    · simp
    intro j ih i ij il
    rcases (lt_succ_iff_le.mp ij).eq_or_lt with rfl | lt
    · exact t.line _ il (fun k hk => ih k hk (hk.le.trans il))
    · exact ih i lt il
  exact t.conclusion (all (t.last+1) _ (lt_add_one _) le_rfl)

/-- This is a sufficient condition still to be proved. Given an alleged proof,
choose a mark request before seeing the table. Supply interpretations for every
table passing F at that request. No standardness or external finiteness is allowed. -/
def Interprets (c : Coding) (Pr : Predicate) : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : V),
    Holds c.isSentence x → Holds c.isPrenex x → Holds Pr x →
    ∃ n : V, ∀ g e s m : V, Code.Data false g e s m n → Nonempty (Trial c x)

theorem lower_of_trials {Pr : Predicate} (h : Interprets c Pr) :
    𝗣𝗔 ⊢ F 🡒 sentence c Pr := by
  apply Arithmetic.complete.{0}
  intro V _ _
  apply Semantics.Imp.models_imply.mpr
  intro f
  apply (sentence_iff c Pr).mpr
  rintro x ⟨closed,prenex,pr⟩
  obtain ⟨n,build⟩ := h V x closed prenex pr
  obtain ⟨_,g,_,e,_,s,_,m,_,data⟩ := (Code.sentence_iff false).mp f n
  obtain ⟨t⟩ := build g e s m data
  exact t.sound

/-- Identify the intended target externally. This does not give quote
correctness for nonstandard proof codes or furnish the trial construction. -/
theorem intended_iff {Pr : Predicate} (a : Correct c) (e : Exact Pr Iteration.theory) :
    (ℕ↓[ℒₒᵣ] ⊧ sentence c Pr) ↔ ∀ i, ArithmeticReflection (Iteration.single i) :=
  (standard_iff Set.subset_union_left a e).trans Iteration.reflection_iff

end Cardinals.Triples.Reflection
end
