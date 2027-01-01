module
public import Replay.FolSyntax

@[expose] public section

/-! Numerical tests for the logical axiom basis. Distinctness is
checked only between variable names. No traversal of variable lists,
substitution algorithm or freshness oracle occurs in the test. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Fol
open Product.Family

def contra : Pattern :=
  let a := Pattern.hole 0
  let b := Pattern.hole 1
  .imp (.imp (.imp a .bot) (.imp b .bot)) (.imp b a)
def quantified : Pattern :=
  let a := Pattern.hole 1
  let b := Pattern.hole 2
  .imp (.all 0 (.imp (.all 0 a) b)) (.imp (.all 0 a) (.all 0 b))
def existsEq : Pattern :=
  .imp (.all 0 (.imp (.eq 0 1) (.all 0 (.hole 2)))) (.hole 2)
def eqTrans : Pattern := .imp (.eq 0 1) (.imp (.eq 0 2) (.eq 1 2))
def left : Pattern := .imp (.eq 0 1) (.imp (.mem 0 2) (.mem 1 2))
def right : Pattern := .imp (.eq 0 1) (.imp (.mem 2 0) (.mem 2 1))
def freshBot : Pattern := .imp .bot (.all 0 .bot)
def freshEq : Pattern := .imp (.eq 1 2) (.all 0 (.eq 1 2))
def freshMem : Pattern := .imp (.mem 1 2) (.all 0 (.mem 1 2))
def commute : Pattern :=
  .imp (.all 0 (.all 1 (.hole 2))) (.all 1 (.all 0 (.hole 2)))
def propagate : Pattern :=
  let a := Pattern.hole 1
  let b := Pattern.hole 2
  .imp (.all 0 (.imp a (.all 0 a))) (.imp (.imp b (.all 0 b))
    (.imp (.imp a b) (.all 0 (.imp a b))))

/-- Restrict slots 1 and 2 to names different from the binder in slot 0. -/
def guarded (p : Pattern) : ArForm :=
  .bex (.var 0) (.bex (.var 1) (.bex (.var 2) (.conj (.neg (.eq (.var 1) (.var 0)))
    (.conj (.neg (.eq (.var 2) (.var 0))) (.eq (.var 3) p.term)))))

theorem guarded_sat {X : Type} [LinearOrder X] (o : Operations X) (p : Pattern) (z : X) :
    (guarded p).sat o [z] ↔ ∃ v : Fin 3 → X, (∀ i, v i ≤ z) ∧
      v 1 ≠ v 0 ∧ v 2 ≠ v 0 ∧ z = p.number o v := by
  simp only [guarded,ArForm.sat,Pattern.eval_term,ArTerm.eval,
    List.getD_cons_succ,List.getD_cons_zero]
  constructor
  · rintro ⟨c,hc,b,hb,a,ha,hj,hk,hz⟩
    refine ⟨_,?_,hj,hk,hz⟩
    intro i
    rcases show i = 0 ∨ i = 1 ∨ i = 2 from by omega with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  rintro ⟨v,hv,hj,hk,hz⟩
  refine ⟨_,hv 2,_,hv 1,_,hv 0,hj,hk,hz.trans (congrArg (Pattern.number p o) ?_)⟩
  funext i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 from by omega with rfl | rfl | rfl <;> rfl

def test : ArForm :=
  disj contra.test (disj quantified.test (disj existsEq.test (disj eqTrans.test
    (disj left.test (disj right.test (disj freshBot.test (disj (guarded freshEq)
      (disj (guarded freshMem) (disj commute.test propagate.test)))))))))

private def slots (a b c : ℕ) (i : Fin 3) : ℕ :=
  match i.val with | 0 => a | 1 => b | _ => c

private theorem accept_fresh (i j k t : ℕ) (hj : j ≠ i) (hk : k ≠ i)
    (p : Pattern) (e : p.number natOps (slots i j k) =
      impCode natOps (pack natOps (pack natOps j k) t)
        (genCode natOps i (pack natOps (pack natOps j k) t))) :
    (guarded p).sat natOps [p.number natOps (slots i j k)] := by
  refine (guarded_sat _ _ _).mpr ⟨slots i j k,?_,hj,hk,rfl⟩
  intro l
  rw [e]
  let a := pack natOps (pack natOps j k) t
  have h := (pack_bounds (pack natOps a (genCode natOps i a)) 3).1
  have h₁ := (pack_bounds (pack natOps j k) t).1.trans
    ((pack_bounds a (genCode natOps i a)).1.trans h)
  have h₀ := (pack_bounds i a).1.trans
    ((pack_bounds _ 4).1.trans ((pack_bounds a (genCode natOps i a)).2.trans h))
  rcases show l = 0 ∨ l = 1 ∨ l = 2 from by omega with rfl | rfl | rfl
  · exact h₀
  · exact (pack_bounds j k).1.trans h₁
  exact (pack_bounds j k).2.trans h₁

theorem adequate : Adequate test Axiom := by
  constructor
  · intro f h
    simp only [test,disj_sat]
    cases h with
    | contra a b => exact .inl (contra.accept (slots a.code b.code 0))
    | quantified i a b => right; exact .inl (quantified.accept (slots i a.code b.code))
    | existsEq i j a => iterate 2 right
                        exact .inl (existsEq.accept (slots i j a.code))
    | eq i j k => iterate 3 right
                  exact .inl (eqTrans.accept (slots i j k))
    | left i j k => iterate 4 right
                    exact .inl (left.accept (slots i j k))
    | right i j k => iterate 5 right
                     exact .inl (right.accept (slots i j k))
    | bot i => iterate 6 right
               exact .inl (freshBot.accept (slots i 0 0))
    | freshEq i j k hj hk =>
      iterate 7 right
      exact .inl (accept_fresh i j k 1 hj hk freshEq rfl)
    | freshMem i j k hj hk =>
      iterate 8 right
      exact .inl (accept_fresh i j k 2 hj hk freshMem rfl)
    | commute i j a =>
      iterate 9 right
      exact .inl (commute.accept (slots i j a.code))
    | propagate i a b =>
      iterate 10 right
      exact propagate.accept (slots i a.code b.code)
  intro z h
  simp only [test,disj_sat,Pattern.test_nat,guarded_sat] at h
  rcases h with ⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩|
    ⟨v,_,hj,hk,rfl⟩|⟨v,_,hj,hk,rfl⟩|⟨v,rfl⟩|⟨v,rfl⟩
  all_goals simp only [contra,quantified,existsEq,eqTrans,left,right,freshBot,freshEq,freshMem,
    commute,propagate,Pattern.number,decode_imp,decode_gen,decode_one,decode_mem,decode_eq,
    show natOps.next 1 = 2 from rfl,show natOps.next natOps.base = 1 from rfl]
  · exact .contra _ _
  · exact .quantified _ _ _
  · exact .existsEq _ _ _
  · exact .eq _ _ _
  · exact .left _ _ _
  · exact .right _ _ _
  · exact .bot _
  · exact .freshEq _ _ _ hj hk
  · exact .freshMem _ _ _ hj hk
  · exact .commute _ _ _
  exact .propagate _ _ _

end Replay.Refutation.Hilbert.Fol
