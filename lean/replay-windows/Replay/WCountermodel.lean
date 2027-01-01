module
public import Replay.WLower

@[expose] public section

/-! A nonstandard winning play supplies the membership table itself.
The structure has the numbers of the cut as its domain. Its membership
relation is read from the bits of one number of the original host. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
open Logic Product.Family Host Arith

variable {X S : Type} [LinearOrder X] {M : Model X S}

theorem read (b : M.Basic) (h : M.eval hasModel [] []) :
    ∃ r : S, Sets.Axioms (Coded.relation M r) ∧ ∃ δ, Woodin (Coded.relation M r) δ := by
  let _ : Nonempty X := ⟨M.ops.base⟩
  obtain ⟨r,hr⟩ := Coded.read_model (Sets.adequate [sentence]) b [] [] h
  exact ⟨r,(models_iff _).mp hr⟩

variable {R : Probe X} {B : Binary R} {D K N : X} {d : ℕ}

/-- The host need not have a pairing projection. This formula just
looks up the bit at the polynomial address. -/
def membership (R : Probe X) (I : X → Prop) (w : X) (x y : Subtype I) :=
  R.digit w (pack R.ops x.val y.val) = true

theorem from_cut {I : X → Prop} (C : R.Cut I) (h : C.model.eval hasModel [] []) :
    ∃ w : X, Sets.Axioms (membership R I w) ∧ ∃ δ, Woodin (membership R I w) δ := by
  obtain ⟨r,hr⟩ := read C.basic h
  obtain ⟨w,rfl⟩ := C.onto r
  exact ⟨w,hr⟩

variable [Countable X]

theorem from_win (kw : Source.Consequence (TheoryAt d) hasModel)
    (laws : R.Laws) (ind : Arith.Scheme B) (big : laws.fuel.Large K)
    (win : Host.Relay.Full.win B D K N) (le : Format.num R d ≤ D) (hn : K < N) :
    ∃ (I : X → Prop) (_ : R.Cut I), I K ∧ (∀ x, I x → x < N) ∧
      ∃ w : X, Sets.Axioms (membership R I w) ∧ ∃ δ, Woodin (membership R I w) δ := by
  obtain ⟨I,C,hk,hN,hm⟩ := Host.Relay.cuts_at laws ind big win le hn
  exact ⟨I,C,hk,hN,from_cut C (kw C.model hm)⟩

/-- A single, possibly nonstandard PA verification. The cut witnesses
the model-existence claim and the *same cut* refutes every candidate
contradiction code it contains. -/
theorem countermodel (kw : Source.Consequence Theory hasModel) {A : Probe X} {a : X → X → X} {ρ : ℕ → X}
    (laws : PA.Basic A.ops) (ind : PA.Scheme A a)
    (big : ∀ i, Format.num A i < ρ 1) (ok : Fm.raw A a ρ PA.feedbackTest) :
    ∃ (R : Probe X) (I : X → Prop) (_ : R.Cut I),
      A.ops = R.ops ∧ I (ρ 1) ∧ (∀ x, I x → x < ρ 0) ∧
      (∀ z, I z → ¬ refutation.sat A.ops [z]) ∧
      ∃ w : X, Sets.Axioms (membership R I w) ∧ ∃ δ, Woodin (membership R I w) δ := by
  obtain ⟨d,h⟩ := Source.compact kw
  obtain ⟨R,eq,_,cuts⟩ := PA.feedback_cuts laws ind big ok
  obtain ⟨I,C,hk,hN,hm⟩ := cuts (max d 50)
  refine ⟨R,I,C,eq,hk,hN,?_,from_cut C (h C.model
    (fun q hq => hm q (hq.mono (le_max_left _ _))))⟩
  intro z hz bad
  rw [eq] at bad
  exact Coded.exclude_semantic h C.model C.basic hm
    ⟨⟨z,hz⟩,(C.inclusion.absolute refutation [⟨z,hz⟩]).mpr bad⟩

/-- If a fixed depth succeeds for arbitrarily large standard budgets,
some countable arithmetic has a win at a nonstandard budget.
Otherwise the threshold lemma would give a standard upper bound. -/
theorem nonstandard_win (h : RWd d) :
    ∃ (Y : Type) (_ : LinearOrder Y) (_ : Countable Y) (A : Probe Y)
      (C : Binary A) (laws : A.Laws), Arith.Scheme C ∧
        ∃ k n, laws.fuel.Large k ∧ k < n ∧ Host.Relay.Full.win C (Format.num A d) k n := by
  by_contra bad
  let p : Fm Empty := .all (.imp (.lt (.var 1) (.var 0))
    (.neg (Arith.Relay.win (num d) (.var 1) (.var 0))))
  have ev {Y : Type} [LinearOrder Y] {A : Probe Y} (C : Binary A) (ρ : ℕ → Y) :
      Fm.eval C Empty.elim ρ p ↔
        ∀ n, ρ 0 < n → ¬ Host.Relay.Full.win C (Format.num A d) (ρ 0) n := by
    simp only [p,Fm.eval,Arith.Relay.eval_win,eval_num,Tm.eval,push]
  obtain ⟨m,pr⟩ := threshold p fun Y ord count A C laws ind k hk =>
    (ev C _).mpr fun n hn win => bad ⟨Y,ord,count,A,C,laws,ind,k,n,hk,hn,win⟩
  have result := pr.sound standardBinary standardLaws (standardScheme standardBinary rfl rfl)
  rw [eventuallyAbove,Fm.eval] at result
  specialize result (m+1)
  rw [Fm.eval,eval_above standardBinary standardLaws,← Host.Uniform.num_eq,
    Natural.standard_num,ev,Natural.standard_num] at result
  obtain ⟨n,hn,win⟩ := h (m+1) (Nat.zero_lt_succ m)
  exact result (Nat.lt_succ_self _) n hn ((Host.Relay.win_iff hn.le).mpr win)

def countable_model : Prop :=
  ∃ (Y : Type) (_ : Countable Y) (r : Y → Y → Prop), Sets.Axioms r ∧ ∃ δ, Woodin r δ

/-- The external model conclusion uses exactly the source proof's
depth. The extra induction needed for the PA statement is unnecessary. -/
theorem fixed_model (kw : Source.Consequence (TheoryAt d) hasModel) (h : RWd d) :
    countable_model := by
  obtain ⟨Y,ord,count,A,C,laws,ind,k,n,hk,hn,win⟩ := nonstandard_win h
  obtain ⟨I,_,_,_,w,hw⟩ := from_win kw laws ind hk win le_rfl hn
  exact ⟨Subtype I,inferInstance,membership A I w,hw⟩

theorem model_of_RW (kw : Source.Consequence Theory hasModel) (h : RW) : countable_model := by
  obtain ⟨d,hp⟩ := Source.compact kw
  apply fixed_model hp
  intro k hk
  obtain ⟨n,hn,win⟩ := h (max d k) (hk.trans_le (le_max_right _ _))
  exact ⟨n,(le_max_right _ _).trans_lt hn,
    rw_weaken (le_max_left _ _) (le_max_right _ _) win⟩

end Replay.Refutation.Hilbert.W
