module
public import Replay.BinaryPA
public import Replay.ArithmeticAtoms
public import Replay.StandardIso

@[expose] public section

/-! Transfer from nonstandard points to a single standard threshold.
Extend the ground calculus by a constant greater than each numeral.
Only finitely many such lower bounds can occur in a closed tableau. -/
set_option autoImplicit false
namespace Replay.Host.Arith
open Ground

variable {X : Type} [LinearOrder X] {R : Probe X}

def above (m : ℕ) : Fm Empty := .lt (num m) (.var 0)

theorem eval_above (B : Binary R) (h : R.Laws) (ρ : ℕ → X) (m : ℕ) :
    Fm.eval B Empty.elim ρ (above m) ↔ h.fuel.numeral m < ρ 0 := by
  have e : Format.num R m = h.fuel.numeral m := by
    induction m with
    | zero => rfl
    | succ i ih => exact congrArg R.ops.next ih
  rw [above,Fm.eval,eval_num,e,Tm.eval]

private def beyond (c : Clause) : Prop :=
  Rule c ∨ ∃ i, c = sat (above i) [.name 0]

private theorem finite_bounds (cs : List Clause) (hc : ∀ c ∈ cs, beyond c) :
    ∃ m : ℕ, ∀ c ∈ cs, Rule c ∨ ∃ i ≤ m, c = sat (above i) [.name 0] := by
  induction cs with
  | nil => exact ⟨0,by simp⟩
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp hc
    obtain ⟨m,hm⟩ := ih tail
    rcases head with h|⟨i,rfl⟩
    · exact ⟨m,List.forall_mem_cons.mpr ⟨Or.inl h,hm⟩⟩
    refine ⟨max i m,List.forall_mem_cons.mpr ⟨Or.inr ⟨i,le_max_left _ _,rfl⟩,?_⟩⟩
    intro a ha
    rcases hm a ha with h|⟨j,hj,rfl⟩
    · exact Or.inl h
    exact Or.inr ⟨j,hj.trans (le_max_right _ _),rfl⟩

def eventuallyAbove (m : ℕ) (p : Fm Empty) : Fm Empty := .all (.imp (above m) p)

theorem threshold (p : Fm Empty)
    (big : ∀ (X : Type) [LinearOrder X] [Countable X] {R : Probe X} (B : Binary R)
      (h : R.Laws), Scheme B → ∀ x, h.fuel.Large x →
        Fm.eval B Empty.elim (push x (fun _ => R.ops.base)) p) :
    ∃ m, Derivable (eventuallyAbove m p) := by
  have proof : Proves beyond (sat (.imp base p) [.name 0]) := by
    apply finite_proof
    intro v hv
    have h : Valid v := fun c hc => hv c (Or.inl hc)
    change v (.sat (.imp base p) [.name 0])
    rw [h.truth,Fm.raw]
    intro hb
    obtain ⟨laws,B,he⟩ := (raw_base _ _ _).mp hb
    have hz : h.stack [] = fun _ => h.host.ops.base := by
      funext i
      simp [Valid.stack]
    rw [← he,Fm.raw_eval,h.stack_cons,hz]
    apply big h.Node B laws (h.scheme B he)
    intro i
    have ht : v (.sat (above i) [.name 0]) := hv _ (.inr ⟨i,rfl⟩)
    rw [h.truth,← he,Fm.raw_eval,eval_above B laws,h.stack_cons] at ht
    exact ht
  obtain ⟨cs,hc,ht⟩ := proof
  obtain ⟨m,hm⟩ := finite_bounds cs hc
  have deriv : Proves (fun c => c ∈ cs) (sat (.imp base p) [.name 0]) :=
    ⟨cs,fun _ => id,ht⟩
  refine ⟨m,complete _ ?_⟩
  intro X order count R B h ind
  rw [eventuallyAbove,Fm.eval]
  intro x
  rw [Fm.eval,eval_above B h]
  intro hx
  have truth : ∀ c ∈ cs, PropForm.eval (valuation B x) c := by
    intro c hc'
    rcases hm _ hc' with r|⟨i,hi,rfl⟩
    · exact valid_valuation B x ind c r
    change Fm.eval B Empty.elim (env B x [.name 0]) (above i)
    rw [eval_above B h,env_cons,G.eval_name]
    exact lt_of_le_of_lt (h.fuel.numeral_strict.monotone hi) hx
  have yes : Fm.eval B Empty.elim (env B x [.name 0]) (.imp base p) :=
    deriv.sound (valuation B x) truth
  have hz : env B x [] = fun _ => R.ops.base := by
    funext i
    simp [env]
  rw [env_cons,G.eval_name,hz,Fm.eval] at yes
  exact yes ((Fm.raw_eval B _ base).mp ((raw_base R _ _).mpr ⟨h,B,rfl⟩))

end Replay.Host.Arith
