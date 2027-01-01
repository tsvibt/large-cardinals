module

public import Cardinals.Triples.AssignmentMatrices

/-!
# Uniform readings of Separation and Replacement

The closure, uniqueness and substitutions are precisely those in the ZFC
axiom test. Equality of outputs is tested by the interpreted equality
relation, so distinct names can represent the same set.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection

namespace Names

private theorem mem01_code : (⌜mem01⌝ : M) =
    qqRel 2 1 ?[qqBvar 0,qqBvar 1] := by
  change qqRel ((2 : ℕ) : M) ((1 : ℕ) : M) ?[qqBvar ((0 : ℕ) : M),qqBvar ((1 : ℕ) : M)] = _
  simp

private theorem mem02_code : (⌜mem02⌝ : M) =
    qqRel 2 1 ?[qqBvar 0,qqBvar 2] := by
  change qqRel ((2 : ℕ) : M) ((1 : ℕ) : M) ?[qqBvar ((0 : ℕ) : M),qqBvar ((2 : ℕ) : M)] = _
  simp

private theorem mem03_code : (⌜mem03⌝ : M) =
    qqRel 2 1 ?[qqBvar 0,qqBvar 3] := by
  change qqRel ((2 : ℕ) : M) ((1 : ℕ) : M) ?[qqBvar ((0 : ℕ) : M),qqBvar ((3 : ℕ) : M)] = _
  simp

private theorem eq01_code : (⌜eq01⌝ : M) =
    qqRel 2 0 ?[qqBvar 0,qqBvar 1] := by
  change qqRel ((2 : ℕ) : M) ((0 : ℕ) : M) ?[qqBvar ((0 : ℕ) : M),qqBvar ((1 : ℕ) : M)] = _
  simp

private theorem oneInThree_code : (oneInThree : M) = ?[qqBvar 0] := by
  rw [oneInThree,vecCode,← Semiterm.quote_eq_encode']
  change (?[qqBvar ((0 : ℕ) : M)] : M) = _
  simp

private theorem swap_code : (swap : M) = ?[qqBvar 1,qqBvar 0] := by
  rw [swap,vecCode,← Semiterm.quote_eq_encode']
  change (?[qqBvar ((1 : ℕ) : M),qqBvar ((0 : ℕ) : M)] : M) = _
  simp

private theorem here_code : (here : M) = ?[qqBvar 0,qqBvar 1] := by
  rw [here,vecCode,← Semiterm.quote_eq_encode']
  change (?[qqBvar ((0 : ℕ) : M),qqBvar ((1 : ℕ) : M)] : M) = _
  simp

private theorem there_code : (there : M) = ?[qqBvar 0,qqBvar 2] := by
  rw [there,vecCode,← Semiterm.quote_eq_encode']
  change (?[qqBvar ((0 : ℕ) : M),qqBvar ((2 : ℕ) : M)] : M) = _
  simp

private theorem twoInFour_code : (twoInFour : M) = ?[qqBvar 0,qqBvar 1] := by
  rw [twoInFour,vecCode,← Semiterm.quote_eq_encode']
  change (?[qqBvar ((0 : ℕ) : M),qqBvar ((1 : ℕ) : M)] : M) = _
  simp

/-- A unary matrix is evaluated with its parameter vector u unchanged. -/
def Separates (D : Names M) (A : Logic ℒₛₑₜ M) (R : M → M → M → Prop) (t u : M) :=
  ∀ X, D.name X → ∃ Y, D.name Y ∧ ∀ z, D.name z →
    (R 1 z Y ↔ R 1 z X ∧ A.sat ?[?[z],u] t)

/-- Equality here is the equality of the interpretation, with tag 0.
The variable z denotes a competing output. -/
def Functional (D : Names M) (A : Logic ℒₛₑₜ M) (R : M → M → M → Prop) (t u : M) :=
  ∀ x, D.name x → ∃ y, D.name y ∧ A.sat ?[?[x,y],u] t ∧
    ∀ z, D.name z → A.sat ?[?[x,z],u] t → R 0 z y

def HasRange (D : Names M) (A : Logic ℒₛₑₜ M) (R : M → M → M → Prop) (t u : M) :=
  ∀ X, D.name X → ∃ Y, D.name Y ∧ ∀ y, D.name y →
    (R 1 y Y ↔ ∃ x, D.name x ∧ R 1 x X ∧ A.sat ?[?[x,y],u] t)

namespace Reads

-- The right conjunct may use the guard declaring the witness a name.
attribute [local congr] and_congr_right
variable {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}
    (a : D.Reads A R) {p t : M}
include a

theorem sep_body (ht : IsSemiformula ℒₛₑₜ 1 t) :
    MatrixLaw A 0 (sepCode t) (fun e => D.Separates A R t e.[1]) := by
  have h : MatrixLaw A 1 t (fun e => A.sat e t) := ⟨by simpa using ht,fun _ => Iff.rfl⟩
  have l := a.atomicLaw (j := 3) 1 (.inr rfl) 0 1 (by decide) (by decide)
  have r := a.atomicLaw (j := 3) 1 (.inr rfl) 0 2 (by decide) (by decide)
  have z := a.allLaw (a.exLaw (a.allLaw (a.iffLaw l
    (a.andLaw r (a.oneLaw h 0 (by decide))))))
  rw [sepCode,mem01_code,mem02_code,oneInThree_code]
  refine ⟨by simpa using z.form,?_⟩
  intro e
  simpa (config := { contextual := true }) [Separates,bound,push,D.read_eq] using z.sat e

theorem unique_body (ht : IsSemiformula ℒₛₑₜ 2 t) :
    MatrixLaw A 0 (uniqueCode t) (fun e => D.Functional A R t e.[1]) := by
  have h : MatrixLaw A 2 t (fun e => A.sat e t) := ⟨by simpa using ht,fun _ => Iff.rfl⟩
  have s := a.twoLaw (j := 2) h 1 0 (by decide) (by decide)
  have cur := a.twoLaw (j := 2) s 0 1 (by decide) (by decide)
  have alt := a.twoLaw (j := 3) s 0 2 (by decide) (by decide)
  have eq := a.atomicLaw (j := 3) 0 (.inl rfl) 0 1 (by decide) (by decide)
  have z := a.allLaw (a.exLaw (a.andLaw cur (a.allLaw (a.impLaw alt eq))))
  unfold uniqueCode
  rw [swap_code,here_code,there_code,eq01_code]
  refine ⟨by simpa using z.form,?_⟩
  intro e
  simpa (config := { contextual := true }) [Functional,bound,push,D.read_eq] using z.sat e

theorem repl_body (ht : IsSemiformula ℒₛₑₜ 2 t) :
    MatrixLaw A 0 (replCode t) (fun e => D.Functional A R t e.[1] → D.HasRange A R t e.[1]) := by
  have h : MatrixLaw A 2 t (fun e => A.sat e t) := ⟨by simpa using ht,fun _ => Iff.rfl⟩
  have l := a.atomicLaw (j := 3) 1 (.inr rfl) 0 1 (by decide) (by decide)
  have r := a.atomicLaw (j := 4) 1 (.inr rfl) 0 3 (by decide) (by decide)
  have body := a.exLaw (a.andLaw r (a.twoLaw h 0 1 (by decide) (by decide)))
  have z := a.impLaw (a.unique_body ht) (a.allLaw (a.exLaw (a.allLaw (a.iffLaw l body))))
  rw [replCode,mem01_code,mem03_code,twoInFour_code]
  refine ⟨by simpa using z.form,?_⟩
  intro e
  simpa (config := { contextual := true }) [HasRange,bound,push,D.read_eq,← two_add_one_eq_three] using z.sat e

theorem separation (ht : IsSemiformula ℒₛₑₜ 1 t)
    (hc : IsClosure ℒₛₑₜ p (sepCode t)) :
    (∀ e, A.sat e p) ↔ ∀ u, D.Separates A R t u := by
  rw [a.closure hc]
  constructor
  · intro h u
    simpa using ((a.sep_body ht).sat (?[0,u] : M)).mp (h _)
  exact fun h e => ((a.sep_body ht).sat e).mpr (h _)

theorem replacement (ht : IsSemiformula ℒₛₑₜ 2 t)
    (hc : IsClosure ℒₛₑₜ p (replCode t)) :
    (∀ e, A.sat e p) ↔ ∀ u, D.Functional A R t u → D.HasRange A R t u := by
  rw [a.closure hc]
  constructor
  · intro h u
    simpa using ((a.repl_body ht).sat (?[0,u] : M)).mp (h _)
  exact fun h e => ((a.repl_body ht).sat e).mpr (h _)

end Reads
end Names

end Cardinals.Triples.Selection
end
