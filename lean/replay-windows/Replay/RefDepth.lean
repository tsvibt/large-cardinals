module
public import Replay.RelayWidth
public import Replay.RefSchemata

@[expose] public section

/-! An explicit bound on the fragment used by soundness. The cost
counts schema arguments, not sizes of proof codes or of the axiom
test. These constants are sufficient bounds, with no optimality claim. -/
set_option autoImplicit false
namespace Replay.Refutation
open Logic Product.Family Host Arith

theorem before_depth : before.depth = 50 := by decide +kernel
theorem valid_depth : Hilbert.valid.depth = 24 := by decide +kernel

variable {d : ℕ} {p ax : ArForm}

theorem exclude_at (hp : Two.Provable (TheoryAt d) (invariant p)) :
    Width.ExcludesAt (max d 50) (refutes p) := by
  intro Y S ord M basic hm
  have inv := M.sound hp (fun q hq => hm q (hq.mono (le_max_left _ _))) [] []
  have ind := hm _ ⟨.induction before,show before.depth ≤ max d 50 by
    rw [before_depth]; exact le_max_right _ _,rfl⟩
  exact (M.noCode_eval _ [] []).mp (no_refutation M basic ind p inv [] [])

namespace Hilbert

/-- The induction formula and the comprehension formula are fixed
before the choice of axiom predicate. All additional uses of source
schemes occur in the given proof of the compositional clauses. -/
theorem exclude_at (hp : Two.Provable (TheoryAt d) (compositional ax)) :
    Width.ExcludesAt (max d 50) (refutes (localRule (extend ax))) := by
  intro Y S ord M basic hm
  obtain ⟨e,v,t⟩ := (compositional_eval M ax [] []).mp
    (M.sound hp (fun q hq => hm q (hq.mono (le_max_left _ _))) [] [])
  have c : Clauses M v e (extend ax) :=
    ⟨t.init,t.reject,t.extend_valid,t.clauses.elim,t.clauses.introAll⟩
  have comp : valid.depth ≤ max d 50 := by rw [valid_depth]; omega
  have ind : before.depth ≤ max d 50 := by rw [before_depth]; omega
  have inv := invariant_of_guard M (localRule (extend ax)) [] [] valid
    (fun u => hm _ ⟨.comprehension valid,comp,rfl⟩ [] [u])
    (guard_of_witness _ _ ((witness_eval M [] [] _).mpr ⟨e,v,c⟩))
  exact (M.noCode_eval _ [] []).mp
    (no_refutation M basic (hm _ ⟨.induction before,ind,rfl⟩) _ inv [] [])

theorem fixed_lower (hp : Two.Provable (TheoryAt d) (compositional ax)) (fixed : Bool) :
    PA.Derivable (.imp (PA.feedbackAt fixed (max d 50)) (Con (extend ax))) :=
  PA.feedbackAt_noCode (exclude_at hp) fixed

theorem fixed_bound (hp : Two.Provable (TheoryAt d) (compositional ax)) (r : ℕ) :
    ∃ m, PA.Derivable (PA.translate (eventuallyAbove m
      (Width.exclude (max d 50) r (refutes (localRule (extend ax)))))) :=
  PA.feedbackAt_exclusion (exclude_at hp) r

theorem fixed_transfer {A : Form → Prop} (h : Adequate ax A)
    (hp : Two.Provable (TheoryAt d) (compositional ax)) :
    (∀ ρ, Fm.raw standard standardBinary.key ρ (Con (extend ax)) ↔
      ¬ Proof (Extend A) Infer .bot) ∧
    (∀ fixed, PA.Derivable (.imp (PA.feedbackAt fixed (max d 50)) (Con (extend ax)))) ∧
    (∀ fixed ρ, Fm.raw standard standardBinary.key ρ
      (PA.feedbackAt fixed (max d 50)) ↔ RWd (max d 50)) :=
  ⟨fun ρ => (consistency_standard _ ρ).trans (not_congr (adequate_iff h.extend_iff)),
    fixed_lower hp,fun fixed ρ => PA.feedbackAt_standard ρ fixed _⟩

end Hilbert
end Replay.Refutation
