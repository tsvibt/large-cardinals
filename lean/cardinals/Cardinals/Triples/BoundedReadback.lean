module

public import Cardinals.Triples.BoundedTransfer

/-!
# Readback for a fixed Σ₁ predicate

Both signs of the verification matrix agree on supported trials.
For downward transfer its witness may lie outside the initial
embedding, and the trial decides which witness to return.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

open Cardinals.Omega
open scoped Cardinals.Triples.Internal

namespace Names.Presents.BottomTests
variable {D : Names M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {s : D.Presents R V} {P : Plan M} {u : M} {d : s.BottomTests P u}
local notation "N" => translation.Model V

open Bounded

theorem Arithmetic.verification (a : d.Arithmetic) {φ : Reflection.Predicate}
    (prep : d.Prepared (Verification.matrix φ).val)
    {i j : M} {x y : translation.Model V} (hi : d.Rep i x) (hj : d.Rep j y) :
    P.Supports u (fun w =>
      Verification.accepts φ (d.value w i) (d.value w j) ↔ Verification.accepts φ x y) := by
  have match2 : d.Matches ![j,i] ![y,x] := by
    intro l
    have cases : l = 0 ∨ l = 1 := by revert l; decide
    rcases cases with rfl | rfl
    · exact hj
    · exact hi
  refine (a.transfer (Verification.matrix φ).bounded prep _ _ match2).imp fun w e => ?_
  have eq : d.value w ∘ ![j,i] = ![d.value w j,d.value w i] := by
    funext l
    have cases : l = 0 ∨ l = 1 := by revert l; decide
    rcases cases with rfl | rfl <;> rfl
  rw [eq] at e
  rw [Verification.accepts_iff,Verification.accepts_iff]
  exact e

theorem Arithmetic.checks (a : d.Arithmetic) {φ : Reflection.Predicate}
    (prep : d.Prepared (Verification.matrix φ).val) : d.Checks φ := by
  intro x y i j hi hj ei ej yes
  exact (a.verification prep (i := i) (j := j) (x := x) (y := y)
    ⟨hi,ei⟩ ⟨hj,ej⟩).imp fun _ e => e.mpr yes

variable {Q : Requests M} {T : Trials M} {r : s.BottomTests (Q.plan T) u}

/-- Local read/write checks only for searches actually used by p. -/
def Searches (r : s.BottomTests (Q.plan T) u) {k : ℕ} (p : ArithmeticSemisentence k) :=
  ∀ {n : ℕ} {pos : Bool} {φ : ArithmeticSemisentence (n+1)}, Needs pos φ p →
    ∀ b (ρ : Fin n → M), r.bot b → (∀ j, r.bot (ρ j)) →
      Nonempty (Request Q T u r.bot r.value pos ⌜φ⌝ b ρ)

theorem Searches.prepare {k : ℕ} {p : ArithmeticSemisentence k}
    (q : r.Searches p) (hs : T.Open u) : r.Prepared p := by
  intro n pos φ path b ρ hb hρ
  obtain ⟨ticket⟩ := q path b ρ hb hρ
  exact ticket.select hs

theorem Arithmetic.downward (a : r.Arithmetic) (hs : T.Open u)
    {A : Logic ℒₛₑₜ M} (aa : D.Reads A R) {φ : Reflection.Predicate}
    (q : r.Searches (Verification.matrix φ).val) (n : M) :
    Holds φ (s.image aa n) → Holds φ n :=
  r.downward aa hs (a.checks (q.prepare hs)) n

theorem Arithmetic.bound (a : r.Arithmetic) (hs : T.Open u)
    {A : Logic ℒₛₑₜ M} (aa : D.Reads A R)
    (q : r.Searches (Verification.matrix syntaxTests.partialTrue).val)
    (n : M) (hit : ∃ y, Witness (s.image aa n) y) :
    ∃ b : M, ∃ y ≤ s.image aa b, Witness (s.image aa n) y :=
  r.bound aa hs (a.checks (q.prepare hs)) n hit

end Names.Presents.BottomTests

end Cardinals.Triples.Selection
end
