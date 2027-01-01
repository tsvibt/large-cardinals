module
public import Replay.RefTruth
public import Replay.RefBool

@[expose] public section

/-! The consistency sentence for a specified arithmetic axiom test.
The hypotheses about external syntax and internal truth are separate. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert
open Logic Product.Family Host Arith

def Con (ax : ArForm) : Fm Empty := consistency (localRule ax)
def Recognizes (ax : ArForm) (A : Form → Prop) : Prop :=
  ∀ x : ℕ, ax.sat natOps [x] ↔ ∃ f : Form, f.code = x ∧ A f

variable {ax : ArForm} {A : Form → Prop}

theorem standard_iff (h : Recognizes ax A) (ρ : ℕ → ℕ) :
    Fm.raw standard standardBinary.key ρ (Con ax) ↔ ¬ Proof A Infer .bot :=
  coding_standard (coding h) (coding_bot h) ρ

theorem executable_iff (h : Recognizes ax A) :
    (∃ s m n, checkTape (localRule ax) s m n = true) ↔ Proof A Infer .bot := by
  exact (checkTape_exists _).trans ((coding h).proof_iff .bot).symm

/-- In each model we use the actual satisfaction set there. One
comprehension instance collects the universally valid formula codes.
The additional induction instance used by Supported.excludes is fixed. -/
theorem supported (hp : Two.Provable Theory (witness ax)) : Supported (localRule ax) := by
  obtain ⟨d,hd⟩ := proof_depth hp
  refine ⟨max d valid.depth,?_⟩
  intro X S ord M _ hm
  apply invariant_of_guard M _ [] [] valid
  · exact fun v => hm _ ⟨.comprehension valid,le_max_right _ _,rfl⟩ [] [v]
  · exact guard_of_witness _ _ (M.sound hd (fun q h => hm q (h.mono (le_max_left _ _))) [] [])

theorem lower (hp : Two.Provable Theory (witness ax)) :
    PA.Derivable (.imp PA.feedback (Con ax)) :=
  (supported hp).lower

theorem cofinal (hp : Two.Provable Theory (witness ax)) :
    PA.Derivable (.imp PA.feedbackOften (Con ax)) :=
  (supported hp).cofinal

theorem bound (hp : Two.Provable Theory (witness ax)) (r : ℕ) :
    ∃ m, PA.Derivable (PA.translate (eventuallyAbove m
      (Arith.Relay.exclude r (refutes (localRule ax))))) :=
  (supported hp).bound r

/-- Both obligations are explicit. An external encoding agreement
cannot stand in for the source proof about internal assignments. -/
theorem transfer (h : Recognizes ax A) (hp : Two.Provable Theory (witness ax)) :
    PA.Pure (Con ax) ∧ (Con ax).arity = 0 ∧
    (∀ ρ, Fm.raw standard standardBinary.key ρ (Con ax) ↔ ¬ Proof A Infer .bot) ∧
    PA.Derivable (.imp PA.feedback (Con ax)) ∧
    PA.Derivable (.imp PA.feedbackOften (Con ax)) :=
  consistency_transfer (coding h) (coding_bot h) (supported hp)

end Replay.Refutation.Hilbert
