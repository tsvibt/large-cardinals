module
public import Replay.WWoodin
public import Replay.WTransfer
public import Replay.WEmbedCases

@[expose] public section

/-! The single remaining input is a source derivation of a coded model.
No axiom or constant postulating that derivation is declared. Both the
two-sorted model sentence and the arithmetic consistency sentence are
fixed before the input is supplied. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
open Logic Product.Family Host Arith

/-- Nonlogical ZFC schemes and fixed axioms, plus one rank sentence. -/
def nonlogical := Sets.axioms [sentence]

/-- Textbook first-order calculus, with equality and membership. -/
def theory (p : Form) := Fol.Textbook p ∨ Sets.nonlogical [sentence] p

def hasModel := Coded.model nonlogical

/-- The instance needed of Koellner–Woodin 7.10, in the source
calculus of this project. We forget the prescribed real. -/
def KW : Prop := Two.Provable Theory hasModel

/-- A unary bounded refutation test and its universal negation. -/
def refutation := refutes (Coded.test nonlogical)
def conW : Fm Empty := Arith.Relay.noCode refutation

theorem hasModel_standard (ns : List ℕ) (ss : List (ℕ → Bool)) :
    standard.ambient.eval hasModel ns ss ↔
      ∃ R : ℕ → ℕ → Prop, Sets.Axioms R ∧ ∃ d, Woodin R d := by
  rw [hasModel,nonlogical,Coded.standard_iff (Sets.adequate [sentence])]
  exact exists_congr fun R => models_iff R

theorem conW_closed : PA.Pure conW ∧ conW.arity = 0 := PA.noCode_closed _

theorem conW_standard (ρ : ℕ → ℕ) :
    Fm.raw standard standardBinary.key ρ conW ↔ ¬ Proof theory Infer .bot :=
  Fol.standard_consistency [sentence] ρ

theorem checker :
    (∃ s m n, checkTape (Coded.test nonlogical) s m n = true) ↔
      Proof theory Infer .bot :=
  Fol.checked_iff [sentence]

theorem lower (kw : KW) : PA.Derivable (.imp PA.feedback conW) :=
  (Coded.supported kw).lower

theorem cofinal (kw : KW) : PA.Derivable (.imp PA.feedbackOften conW) :=
  (Coded.supported kw).cofinal

theorem fixed {d : ℕ} (kw : Two.Provable (TheoryAt d) hasModel) (exactDepth : Bool) :
    PA.Derivable (.imp (PA.feedbackAt exactDepth (max d 50)) conW) :=
  PA.feedbackAt_noCode (Coded.exclude_at kw) exactDepth

theorem finite_depth (kw : KW) :
    ∃ d, ∀ exactDepth, PA.Derivable (.imp (PA.feedbackAt exactDepth d) conW) := by
  obtain ⟨d,h⟩ := proof_depth kw
  exact ⟨max d 50,fixed h⟩

/-- For every fixed tower height, one sufficiently late winning budget
rules out refutations up to that tower. The conclusion is a PA derivation. -/
theorem finite_bound {d : ℕ} (kw : Two.Provable (TheoryAt d) hasModel) (r : ℕ) :
    ∃ m, PA.Derivable (PA.translate (eventuallyAbove m
      (Width.exclude (max d 50) r refutation))) :=
  PA.feedbackAt_exclusion (Coded.exclude_at kw) r

theorem calibration (kw : KW) :
    (∀ ρ, Fm.raw standard standardBinary.key ρ PA.feedback ↔ RW) ∧
    (∀ ρ, Fm.raw standard standardBinary.key ρ conW ↔ ¬ Proof theory Infer .bot) ∧
    PA.Derivable (.imp PA.feedback conW) :=
  ⟨PA.feedback_standard,conW_standard,lower kw⟩

end Replay.Refutation.Hilbert.W
