module

public import Cardinals.Triples.BoundedQuantifier

/-!
# Comparison by arithmetic syntax induction

Only the bodies of quantifiers in the given standard formula
generate requests. Existentials use a witness search and universals
a counterexample search. All inputs may be nonstandard.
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

namespace Bounded

/-- The two starting cases select the body of a binder. The other
cases lift such an occurrence through its surrounding context. -/
inductive Needs {n : ℕ} (pos : Bool) (φ : ArithmeticSemisentence (n+1)) :
    {k : ℕ} → ArithmeticSemisentence k → Prop
  | all (t : ClosedSemiterm ℒₒᵣ n) (sign : pos = false) :
    Needs pos φ (∀¹[“#0 < !!(Rew.bShift t)”] φ)
  | ex (t : ClosedSemiterm ℒₒᵣ n) (sign : pos = true) :
    Needs pos φ (∃¹[“#0 < !!(Rew.bShift t)”] φ)
  | andL {k} {p q : ArithmeticSemisentence k} : Needs pos φ p → Needs pos φ (p ⋏ q)
  | andR {k} {p q : ArithmeticSemisentence k} : Needs pos φ q → Needs pos φ (p ⋏ q)
  | orL {k} {p q : ArithmeticSemisentence k} : Needs pos φ p → Needs pos φ (p ⋎ q)
  | orR {k} {p q : ArithmeticSemisentence k} : Needs pos φ q → Needs pos φ (p ⋎ q)
  | underAll {k} {p : ArithmeticSemisentence (k+1)} (t : ClosedSemiterm ℒₒᵣ k) :
    Needs pos φ p → Needs pos φ (∀¹[“#0 < !!(Rew.bShift t)”] p)
  | underEx {k} {p : ArithmeticSemisentence (k+1)} (t : ClosedSemiterm ℒₒᵣ k) :
    Needs pos φ p → Needs pos φ (∃¹[“#0 < !!(Rew.bShift t)”] p)

end Bounded

theorem Plan.supports_all {P : Plan M} {u : M} {p : M → Prop} (h : ∀ w, p w) :
    P.Supports u p :=
  ⟨∅,by simp,0,0,fun w _ _ => h w⟩

open Cardinals.Omega
open scoped Cardinals.Triples.Internal

namespace Names.Presents.BottomTests
variable {D : Names M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {s : D.Presents R V} {P : Plan M} {u : M} {d : s.BottomTests P u}
local notation "N" => translation.Model V

open Bounded FFL.FirstOrder.Semiterm

def Prepared (d : s.BottomTests P u) {k : ℕ} (p : ArithmeticSemisentence k) :=
  ∀ {n : ℕ} {pos : Bool} {φ : ArithmeticSemisentence (n+1)}, Needs pos φ p → d.Picks pos φ

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem all_iff {n : ℕ} (v : Fin n → M) (t : ClosedSemiterm ℒₒᵣ n)
    (φ : ArithmeticSemisentence (n+1)) :
    M ⊧/v (∀¹[“#0 < !!(Rew.bShift t)”] φ) ↔
      ¬∃ i < valb v t, signed false (M ⊧/(i :> v) φ) := by
  simp [Semiformula.Evalb, valb, Function.comp_def, signed]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem ex_iff {n : ℕ} (v : Fin n → M) (t : ClosedSemiterm ℒₒᵣ n)
    (φ : ArithmeticSemisentence (n+1)) :
    M ⊧/v (∃¹[“#0 < !!(Rew.bShift t)”] φ) ↔
      ∃ i < valb v t, signed true (M ⊧/(i :> v) φ) := by
  simp [Semiformula.Evalb, valb, Function.comp_def, signed]

theorem Arithmetic.transfer (a : d.Arithmetic) {n : ℕ} {p : ArithmeticSemisentence n}
    (hp : ℬ[<, ℒₒᵣ].Closure p) (ready : d.Prepared p) : d.Agrees p := by
  induction hp using Bounding.Closure.arithmetic_induction with
  | verum | falsum => exact fun _ _ _ => Plan.supports_all fun _ => Iff.rfl
  | eq _ t r => exact fun _ _ h => (a.atomic h t r).imp fun _ e => e.1
  | neq _ t r => exact fun _ _ h => (a.atomic h t r).imp fun _ e => not_congr e.1
  | lt _ t r => exact fun _ _ h => (a.atomic h t r).imp fun _ e => e.2
  | nlt _ t r => exact fun _ _ h => (a.atomic h t r).imp fun _ e => not_congr e.2
  | and _ _ _ _ _ ih ik =>
    intro ρ σ h
    have left := ih (fun e => ready (.andL e)) ρ σ h
    have right := ik (fun e => ready (.andR e)) ρ σ h
    exact (left.and right).imp fun _ e => and_congr e.1 e.2
  | or _ _ _ _ _ ih ik =>
    intro ρ σ h
    have left := ih (fun e => ready (.orL e)) ρ σ h
    have right := ik (fun e => ready (.orR e)) ρ σ h
    exact (left.and right).imp fun _ e => or_congr e.1 e.2
  | ball _ t φ hφ ih =>
    intro ρ σ h
    have body := ih (fun e => ready (.underAll t e))
    exact (a.quantifier h false t hφ body (ready (.all t rfl))).imp fun _ e =>
      (all_iff _ t φ).trans ((not_congr e).trans (all_iff _ t φ).symm)
  | bex _ t φ hφ ih =>
    intro ρ σ h
    have body := ih (fun e => ready (.underEx t e))
    exact (a.quantifier h true t hφ body (ready (.ex t rfl))).imp fun _ e =>
      (ex_iff _ t φ).trans (e.trans (ex_iff _ t φ).symm)

end Names.Presents.BottomTests

end Cardinals.Triples.Selection
end
