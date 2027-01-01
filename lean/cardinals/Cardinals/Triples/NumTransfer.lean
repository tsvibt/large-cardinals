module

public import Cardinals.Triples.NumSearch

/-!
# Transferring a fixed bounded formula by its search traces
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

namespace Profile.Bottom

variable {P : V → Prop} {M : V} {S : V → V → V → Prop}
open FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable (A : ArithmeticModel N s a P S)
open Cardinals.Omega
open scoped Cardinals.Triples.Internal
variable [A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]

namespace ArithmeticModel
local notation "OmegaQ" => translation.Model A.system.world.Sets
open Filter
open scoped Filter
variable {L : Filter (Page V)}

open FFL.FirstOrder.Semiterm Selection.Bounded
variable {n : ℕ}

def Prepared (L : Filter (Page V)) {k : ℕ} (p : ArithmeticSemisentence k) :=
  ∀ {m : ℕ} {pos : Bool} {φ : ArithmeticSemisentence (m+1)}, Needs pos φ p →
    ℬ[<, ℒₒᵣ].Closure φ → A.SearchTrace L pos φ

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem all_iff {n : ℕ} (v : Fin n → V) (t : ClosedSemiterm ℒₒᵣ n)
    (φ : ArithmeticSemisentence (n+1)) :
    V ⊧/v (∀¹[“#0 < !!(Rew.bShift t)”] φ) ↔
      ¬∃ i < valb v t, signed false (V ⊧/(i :> v) φ) := by
  simp [Semiformula.Evalb, valb, Function.comp_def, Selection.Bounded.signed]

omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem ex_iff {n : ℕ} (v : Fin n → V) (t : ClosedSemiterm ℒₒᵣ n)
    (φ : ArithmeticSemisentence (n+1)) :
    V ⊧/v (∃¹[“#0 < !!(Rew.bShift t)”] φ) ↔
      ∃ i < valb v t, signed true (V ⊧/(i :> v) φ) := by
  simp [Semiformula.Evalb, valb, Function.comp_def, Selection.Bounded.signed]

variable (wide : Along P s L) (g : A.GraphTraces L)
include wide g

theorem project_quantifier (σ : Fin n → OmegaQ) (pos : Bool) (t : ClosedSemiterm ℒₒᵣ n)
    {φ : ArithmeticSemisentence (n+1)} (ih : A.Agrees L φ) (cut : A.SearchTrace L pos φ) :
    ∀ᶠ G in L, (∃ i < valb (A.project G ∘ σ) t, signed pos (V ⊧/(i :> A.project G ∘ σ) φ)) ↔
      (∃ x < valb σ t, signed pos (OmegaQ ⊧/(x :> σ) φ)) := by
  refine ((A.project_term wide g σ t).and (A.project_search wide σ (valb σ t) pos ih cut)).mono ?_
  rintro G ⟨eq,e⟩
  rw [← eq]
  exact e

theorem project_formula {p : ArithmeticSemisentence n} (hp : ℬ[<, ℒₒᵣ].Closure p)
    (ready : A.Prepared L p) : A.Agrees L p := by
  induction hp using Bounding.Closure.arithmetic_induction with
  | verum | falsum => exact fun _ => Eventually.of_forall fun _ => Iff.rfl
  | eq _ t r => exact fun σ => (A.project_atomic wide g σ t r).mono fun _ e => e.1
  | neq _ t r => exact fun σ => (A.project_atomic wide g σ t r).mono fun _ e => not_congr e.1
  | lt _ t r => exact fun σ => (A.project_atomic wide g σ t r).mono fun _ e => e.2
  | nlt _ t r => exact fun σ => (A.project_atomic wide g σ t r).mono fun _ e => not_congr e.2
  | and _ _ _ _ _ ih ik =>
    intro σ
    have left := ih (fun e => ready (.andL e)) σ
    have right := ik (fun e => ready (.andR e)) σ
    exact (left.and right).mono fun _ e => and_congr e.1 e.2
  | or _ _ _ _ _ ih ik =>
    intro σ
    have left := ih (fun e => ready (.orL e)) σ
    have right := ik (fun e => ready (.orR e)) σ
    exact (left.and right).mono fun _ e => or_congr e.1 e.2
  | ball _ t φ hφ ih =>
    intro σ
    have body := ih (fun e => ready (.underAll t e))
    exact (A.project_quantifier wide g σ false t body (ready (.all t rfl) hφ)).mono fun _ e =>
      (all_iff _ t φ).trans ((not_congr e).trans (all_iff _ t φ).symm)
  | bex _ t φ hφ ih =>
    intro σ
    have body := ih (fun e => ready (.underEx t e))
    exact (A.project_quantifier wide g σ true t body (ready (.ex t rfl) hφ)).mono fun _ e =>
      (ex_iff _ t φ).trans (e.trans (ex_iff _ t φ).symm)

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
