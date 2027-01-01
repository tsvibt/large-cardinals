module
public import Replay.RefCheck

@[expose] public section

/-! A Hilbert proof line is an axiom instance, an application of
modus ponens, or a universal generalization. The arithmetic axiom
test is a parameter, with one free slot for the formula code. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert
open Product.Family
variable {X : Type} (o : Operations X)

def three : X := o.next (o.next (o.next o.base))
def impCode (a c : X) := pack o (pack o a c) (three o)
def genCode (i a : X) := pack o (pack o i a) (o.next (three o))

def step [LE X] (ax : ArForm) (a b c : X) : Prop :=
  (a = o.base ∧ b = o.base ∧ ax.sat o [c]) ∨
  (a ≠ o.base ∧ c ≠ o.base ∧ b = impCode o a c) ∨
  (a ≠ o.base ∧ b = a ∧ ∃ i, i ≤ c ∧ c = genCode o i a)

def disj (p q : ArForm) := ArForm.neg (.conj (.neg p) (.neg q))
def tag : ArTerm := .succ (.succ (.succ .zero))

def localRule (ax : ArForm) : ArForm :=
  let a := ArTerm.var 0
  let b := ArTerm.var 1
  let c := ArTerm.var 2
  let start := ArForm.conj (.eq a .zero) (.conj (.eq b .zero) (put [c] ax))
  let mp := ArForm.conj (.neg (.eq a .zero)) (.conj (.neg (.eq c .zero))
    (.eq b (Code.pair (Code.pair a c) tag)))
  let gen := ArForm.conj (.neg (.eq a .zero)) (.conj (.eq b a)
    (.bex c (.eq (.var 3) (Code.pair (Code.pair (.var 0) (.var 1)) (.succ tag)))))
  disj start (disj mp gen)

theorem disj_sat [LE X] (p q : ArForm) (vs : List X) :
    (disj p q).sat o vs ↔ p.sat o vs ∨ q.sat o vs := by
  simp only [disj,ArForm.sat]
  tauto

theorem rule_iff [LE X] (ax : ArForm) (a b c : X) :
    rule (localRule ax) o a b c ↔ step o ax a b c := by
  simp only [rule,localRule,disj_sat,ArForm.sat,put_sat,List.map_cons,List.map_nil,
    Code.pair,ArTerm.eval,List.getD_cons_zero,List.getD_cons_succ,step,impCode,
    genCode,pack,tag,three,ne_eq]

end Replay.Refutation.Hilbert
