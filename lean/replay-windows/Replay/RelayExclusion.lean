module
public import Replay.RelayCountermodel

@[expose] public section

/-! No code satisfies a given bounded check. This is the consistency
form of the transfer. The check and the source proof ruling out all
its codes must be supplied. No soundness assumption about the check
at nonstandard numbers is needed. -/
set_option autoImplicit false
namespace Replay
open Logic Product.Family

/-- Close a unary arithmetic test, supplying zero for all higher
indices. The outer existential searches for the offending code. -/
def Logic.Two.noCode (p : ArForm) : Two :=
  .neg (.exNum (.exNum (.conj (.isZero 0)
    (p.toTwo.rename (fun i => if i = 0 then 1 else 0) id))))

namespace Host

theorem Model.noCode_eval {X S : Type} [LinearOrder X] (M : Model X S)
    (p : ArForm) (ns : List X) (ss : List S) :
    M.eval (Two.noCode p) ns ss ↔ ¬ ∃ x, p.sat M.ops [x] := by
  simp only [Two.noCode,Model.eval,List.getD_cons_zero,exists_eq_left]
  refine not_congr (exists_congr fun x => ?_)
  rw [← M.toTwo_eval p [x] ss]
  apply Model.rename_eval
  · intro i
    cases i <;> rfl
  · exact fun _ => rfl

namespace Arith.Relay

def noCode (p : ArForm) : Fm Empty := .neg (.ex (arForm [.var 0] p))

/-- One free budget. A win at any horizon rules out all offending
codes through the given tower. -/
def exclude (r : ℕ) (p : ArForm) : Fm Empty :=
  .all (.imp (test (.var 1) (.var 0))
    (.neg (.ex (.conj (.neg (.lt (towerTerm r (.var 2)) (.var 0)))
      (arForm [.var 0] p)))))

variable {X : Type} [LinearOrder X] {R : Probe X} (B : Binary R) (ρ : ℕ → X)
  (p : ArForm)

theorem eval_noCode :
    Fm.eval B Empty.elim ρ (noCode p) ↔ ¬ ∃ x, p.sat R.ops [x] := by
  simp only [noCode,Fm.eval,eval_arForm,List.map_cons,List.map_nil,Tm.eval,push]

theorem eval_exclude (r : ℕ) :
    Fm.eval B Empty.elim ρ (exclude r p) ↔
      ∀ N, Host.Relay.Full.win B (ρ 0) (ρ 0) N →
        ¬ ∃ x, x ≤ tower R r (ρ 0) ∧ p.sat R.ops [x] := by
  simp only [exclude,Fm.eval,eval_test,eval_arForm,eval_towerTerm,List.map_cons,
    List.map_nil,Tm.eval,push,not_lt]

/-- A fixed fragment excludes the code in every interpretation with
the indicated arithmetic. This admits a model argument which uses
induction in that fragment on a potentially nonstandard proof. -/
def excludes (p : ArForm) : Prop :=
  ∃ d, ∀ {X S : Type} [LinearOrder X] (M : Model X S), M.Basic →
    (∀ q, TheoryAt d q → ∀ ns ss, M.eval q ns ss) → ¬ ∃ x, p.sat M.ops [x]

theorem excludes_of_proof (hp : Two.Provable Theory (Two.noCode p)) : excludes p := by
  obtain ⟨d,hd⟩ := proof_depth hp
  exact ⟨d,fun M _ hm => (M.noCode_eval p [] []).mp (M.sound hd hm [] [])⟩

theorem fragment_exclusion (hp : excludes p) (r : ℕ) :
    ∃ m, Derivable (eventuallyAbove m (exclude r p)) := by
  obtain ⟨d,hd⟩ := hp
  apply threshold
  intro Y ord count A C laws ind K big
  rw [eval_exclude]
  rintro N ht ⟨x,hx,code⟩
  obtain ⟨I,M,hk,_,hm⟩ := Host.Relay.cuts laws ind big ht d
  let y : Subtype I := ⟨x,M.down _ _ (M.tower_mem hk r) hx⟩
  have bad := (M.inclusion.absolute p [y]).mpr code
  exact hd M.model M.basic hm ⟨y,bad⟩

theorem fragment_often (hp : excludes p) : Derivable (.imp often (noCode p)) := by
  obtain ⟨m,proof⟩ := fragment_exclusion p hp 0
  apply complete
  intro Y ord count A C laws ind
  rw [Fm.eval,eval_often,eval_noCode]
  rintro hw ⟨x,hx⟩
  obtain ⟨K,hk,N,_,ht⟩ := hw (max x (laws.fuel.numeral m))
  have h := proof.sound C laws ind
  rw [eventuallyAbove,Fm.eval] at h
  specialize h K
  rw [Fm.eval,eval_above C laws,eval_exclude] at h
  exact h (lt_of_le_of_lt (le_max_right _ _) hk) N ht
    ⟨x,(le_max_left _ _).trans hk.le,hx⟩

variable (hp : Two.Provable Theory (Two.noCode p))
include hp

theorem exclusion (r : ℕ) : ∃ m, Derivable (eventuallyAbove m (exclude r p)) :=
  fragment_exclusion p (excludes_of_proof p hp) r

theorem often_noCode : Derivable (.imp often (noCode p)) :=
  fragment_often p (excludes_of_proof p hp)

end Arith.Relay

namespace PA
open Arith
variable (p : ArForm)

theorem noCode_closed : Pure (Arith.Relay.noCode p) ∧ (Arith.Relay.noCode p).arity = 0 := by
  refine ⟨pure_arForm (ts := [.var 0]) (by simp [PureTm]) p,?_⟩
  exact Nat.sub_eq_zero_of_le (matrix (ts := [.var 0]) (n := 1) (by simp [Tm.arity]) p)

theorem exclude_closed (r m : ℕ) :
    (translate (eventuallyAbove m (Arith.Relay.exclude r p))).arity = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (arity_translate _).trans
  have := matrix (ts := [.var 0]) (n := 1) (by simp [Tm.arity]) p
  simp only [eventuallyAbove,above,Arith.Relay.exclude,Arith.Relay.test,Fm.arity,
    Arith.Relay.test_arity,arity_num,arity_tower,Tm.arity]
  omega

variable (hp : Two.Provable Theory (Two.noCode p))
include hp

theorem feedback_exclusion (r : ℕ) :
    ∃ m, Derivable (translate (eventuallyAbove m (Arith.Relay.exclude r p))) := by
  obtain ⟨m,proof⟩ := Arith.Relay.exclusion p hp r
  exact ⟨m,(translate_iff _).mpr proof⟩

theorem feedbackOften_noCode : Derivable (.imp feedbackOften (Arith.Relay.noCode p)) :=
  transfer_imp (noCode_closed p).1 (Arith.Relay.often_noCode p hp)

theorem feedback_noCode : Derivable (.imp feedback (Arith.Relay.noCode p)) := by
  refine complete ⟨feedback_closed.1,(noCode_closed p).1⟩ ?_
  intro Y ord count A k laws ind
  exact fun h => (feedbackOften_noCode p hp).sound laws ind (feedback_often.sound laws ind h)

end PA
end Host
end Replay
