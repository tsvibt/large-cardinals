module
public import Replay.RefCheck
public import Replay.RefInvariant
public import Replay.RelayExclusion

@[expose] public section

/-! Induction on proof lines in an arbitrary model. A single
two-sorted induction instance works for all rules and all nonstandard
tapes. No recursion in Lean on the length of such a tape is involved. -/
set_option autoImplicit false
namespace Replay.Refutation
open Logic Product.Family Host

/-- Parameters t,s,m,n. Check all conclusions at indices i below t
through the last line n. Inside both quantifiers the environment is
x,i,t,s,m,n. The set at slot zero records the admissible conclusions. -/
def before : Two :=
  let read := put [.var 3,.var 4,.var 1,.var 0] Code.read
  .allNum ((Two.lt 0 1).imp ((Two.neg (.lt 4 0)).imp
    (.allNum (read.toTwo.imp (.mem 0 0)))))

variable {X S : Type} [LinearOrder X] (M : Model X S)

theorem before_eval (t s m n : X) (v : S) :
    M.eval before [t,s,m,n] [v] ↔
      ∀ i, i < t → i ≤ n → ∀ x, entry M.ops s m i x → M.mem v x = true := by
  simp only [before,Model.allNum_eval,Model.imp_eval,Model.eval,Model.toTwo_eval,
    List.getD_cons_zero,List.getD_cons_succ,not_lt,put_sat,List.map_cons,List.map_nil,
    ArTerm.eval,Code.read_sat]

/-- The same induction instance suffices even if the relation on
premises and conclusion has high bounded quantifier complexity. -/
theorem sound (basic : M.Basic) (ind : ∀ ns ss, M.eval before.induct ns ss)
    (p : ArForm) (inv : M.eval (invariant p) [] []) (s m n : X) :
    ¬ checked M.ops p s m n := by
  obtain ⟨v,hz,ho,close⟩ := (invariant_eval M p [] []).mp inv
  intro check
  have h := (M.induct_eval before [s,m,n] [v]).mp (ind [s,m,n] [v])
  simp only [before_eval] at h
  have last := h (fun i hi => (not_lt_of_ge (basic.least i) hi).elim) ?_
    (M.ops.next n) n ((basic.next_le n _).mp le_rfl) le_rfl _ check.1
  · exact Bool.false_ne_true (ho.symm.trans last)
  intro t ih i hit hin x hx
  have le : i ≤ t := le_of_not_gt fun l => not_le_of_gt hit ((basic.next_le _ _).mpr l)
  by_cases e : x = M.ops.base
  · exact e.symm ▸ hz
  obtain ⟨j,hj,lj,k,hk,lk,a,_,b,_,ha,hb,r⟩ := check.2 _ hin x hx.1 hx e
  exact close a b x (ih j (lj.trans_le le) (hj.trans hin) a ha)
    (ih k (lk.trans_le le) (hk.trans hin) b hb) r

/-- This is an implication between satisfaction statements in the
given two-sorted structure, including all its internal codes. -/
theorem no_refutation (basic : M.Basic) (ind : ∀ ns ss, M.eval before.induct ns ss)
    (p : ArForm) (inv : M.eval (invariant p) [] []) (ns : List X) (ss : List S) :
    M.eval (Two.noCode (refutes p)) ns ss := by
  rw [Model.noCode_eval]
  rintro ⟨z,hz⟩
  obtain ⟨s,_,m,_,n,_,_,check⟩ := (refutes_sat M.ops p z).mp hz
  exact sound M basic ind p inv s m n check

end Replay.Refutation
