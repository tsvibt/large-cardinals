module

public import Cardinals.Triples.UnaryAgreement

/-!
# Stating the two unary recording requests in the selected language

A record compares one numerical equation token with one fixed
three-variable set formula in the existing compiler. There is no
reference to the set quotient in the request itself.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language SetTheory Cardinals.Omega

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {U : Names M} {R : M → M → M → Prop} {A : Logic ℒₛₑₜ M}

namespace Names.Presents
variable {V : Type*} [SetStructure V] (s : U.Presents R V) (a : U.Reads A R)

theorem tuple_three (k i j : M) :
    s.tuple 3 (push k (push i (push j 0))) = ![s.view k,s.view i,s.view j] := by
  funext t
  have cases : t = 0 ∨ t = 1 ∨ t = 2 := by revert t; decide
  rcases cases with rfl | rfl | rfl <;> simp [tuple,view,bound,push]

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
include a

theorem plus_iff (k i j : M) :
    A.sat (push k (push i (push j 0))) ⌜plusSpec.resultDef⌝ ↔
      s.view k = plus (s.view i) (s.view j) := by
  rw [s.standard a,s.tuple_three]
  exact plus_defined.iff ![s.view k,s.view i,s.view j]

theorem times_iff (k i j : M) :
    A.sat (push k (push i (push j 0))) ⌜timesSpec.resultDef⌝ ↔
      s.view k = times (s.view i) (s.view j) := by
  rw [s.standard a,s.tuple_three]
  exact times_defined.iff ![s.view k,s.view i,s.view j]

end Names.Presents

namespace Bounded
open Names
variable {X C N : Type*} [Zero N] [LT N] {D : LabelData X C N}
    {L : D.Cells} {Q : Requests M} {T : Trials M} {u : M}
    {p : L.rows.Naming U R} {h : L.rows.Codes}
    {B : Compiler ℒₛₑₜ Q T u}

/-- The bound names, compiler and numerical tests all use a single history. -/
def FilterRequest (p : L.rows.Naming U R) (B : Compiler ℒₛₑₜ Q T u)
    (code : M) (token : M → M → M → M) :=
  ∀ j, p.bot j → ∃ c, c ≠ D.bottom ∧ Q.Provides T u L c (fun _ z =>
    ∃ i k, p.bot i ∧ p.bot k ∧ p.label i = z ∧
      Q.chosen T u (B.pos (push k (push i (push j 0))) code) ∧ Q.chosen T u (token i j k))

theorem FilterRequest.rows {code : M} {token : M → M → M → M}
    (r : FilterRequest p B code token) (hs : T.Open u) {f : h.World → h.World → h.World}
    (correct : ∀ k i j, (B.logic hs).sat (push k (push i (push j 0))) code ↔
      (p.presents h).view k = f ((p.presents h).view i) ((p.presents h).view j)) :
    UnaryRequests p h f Q T u token := by
  unfold UnaryRequests agreeOn
  simp only [← correct]
  exact r

theorem filter_arithmetic (hs : T.Open u) (a : U.Reads (B.logic hs) R)
    [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]
    {d : (p.presents h).BottomTests (Q.plan T) u} (names : d.bot = p.bot)
    (o : d.Ordered)
    (add : GraphTests Q T u d.bot d.value (· + ·))
    (mul : GraphTests Q T u d.bot d.value (· * ·))
    (ra : FilterRequest p B ⌜plusSpec.resultDef⌝ add.token)
    (rm : FilterRequest p B ⌜timesSpec.resultDef⌝ mul.token) : d.Arithmetic :=
  o.arithmetic_of_agreement
    (unary_agreement hs names o add (ra.rows hs ((p.presents h).plus_iff a)))
    (unary_agreement hs names o mul (rm.rows hs ((p.presents h).times_iff a)))

end Bounded
end Cardinals.Triples.Selection
end
