module
public import Replay.RefSubst

@[expose] public section

/-! Bounded proof checking over an arbitrary local arithmetic rule.
The code contains a Gödel remainder tape and the index of the last
line. All tests, including the search for references, are bounded. -/
set_option autoImplicit false
namespace Replay.Refutation
open Product.Family

/-- Head variables of a local inference are the two premises, then
the conclusion. Zero may always be cited. One denotes absurdity. -/
def rule {X : Type} [LE X] (p : ArForm) (o : Operations X) (a b c : X) : Prop :=
  p.sat o [a,b,c]

section
variable {X : Type} [LinearOrder X] (o : Operations X)

def entry (s m i x : X) : Prop :=
  let d := o.plus (o.next o.base) (o.times (o.next i) m)
  x ≤ s ∧ ∃ q, q ≤ s ∧ s = o.plus (o.times q d) x ∧ x < d

def reason (p : ArForm) (s m i x : X) : Prop :=
  x ≠ o.base →
    ∃ j, j ≤ i ∧ j < i ∧ ∃ k, k ≤ i ∧ k < i ∧
      ∃ a, a ≤ s ∧ ∃ b, b ≤ s ∧ entry o s m j a ∧ entry o s m k b ∧ rule p o a b x

def checked (p : ArForm) (s m n : X) : Prop :=
  entry o s m n (o.next o.base) ∧
    ∀ i, i ≤ n → ∀ x, x ≤ s → entry o s m i x → reason o p s m i x
end

namespace Code
def ball (t : ArTerm) (f : ArForm) : ArForm := .neg (.bex t (.neg f))
def imp (p q : ArForm) : ArForm := .neg (.conj p (.neg q))
def lt (t u : ArTerm) : ArForm := .neg (.le u t)

def pair (t u : ArTerm) : ArTerm :=
  let h := ArTerm.succ (.add t u)
  .add (.mul h h) t

/-- Variables s,m,i,x. Inside the existential the quotient is at 0. -/
def read : ArForm :=
  let d := ArTerm.add (.succ .zero) (.mul (.succ (.var 3)) (.var 2))
  .conj (.le (.var 3) (.var 0))
    (.bex (.var 0) (.conj (.eq (.var 1) (.add (.mul (.var 0) d) (.var 4)))
      (lt (.var 4) d)))

/-- Variables s,m,i,x. At the rule check the stack is b,a,k,j,s,m,i,x. -/
def cite (p : ArForm) : ArForm :=
  let first := put [.var 4,.var 5,.var 3,.var 1] read
  let second := put [.var 4,.var 5,.var 2,.var 0] read
  let infer := put [.var 1,.var 0,.var 7] p
  let values := ArForm.bex (.var 2) (.bex (.var 3)
    (.conj first (.conj second infer)))
  let refs := ArForm.bex (.var 2) (.conj (lt (.var 0) (.var 3))
    (.bex (.var 3) (.conj (lt (.var 0) (.var 4)) values)))
  imp (.neg (.eq (.var 3) .zero)) refs

/-- Variables s,m,n. At a challenged line the stack is x,i,s,m,n.
Every matching entry is checked, so no uniqueness premise is needed. -/
def verify (p : ArForm) : ArForm :=
  let args : List ArTerm := [.var 2,.var 3,.var 1,.var 0]
  .conj (put [.var 0,.var 1,.var 2,.succ .zero] read)
    (ball (.var 2) (ball (.var 1) (imp (put args read) (put args (cite p)))))

variable {X : Type} [LinearOrder X] (o : Operations X)

theorem ball_sat (t : ArTerm) (f : ArForm) (vs : List X) :
    (ball t f).sat o vs ↔ ∀ i, i ≤ t.eval o vs → f.sat o (i :: vs) := by
  simp [ball,ArForm.sat]

theorem imp_sat (p q : ArForm) (vs : List X) :
    (imp p q).sat o vs ↔ (p.sat o vs → q.sat o vs) := by
  simp [imp,ArForm.sat]

theorem lt_sat (t u : ArTerm) (vs : List X) :
    (lt t u).sat o vs ↔ t.eval o vs < u.eval o vs := not_le

theorem read_sat (s m i x : X) :
    read.sat o [s,m,i,x] ↔ entry o s m i x := by
  simp only [read,ArForm.sat,lt_sat,ArTerm.eval,List.getD_cons_succ,List.getD_cons_zero,entry]

set_option maxHeartbeats 800000 in
theorem cite_sat (p : ArForm) (s m i x : X) :
    (cite p).sat o [s,m,i,x] ↔ reason o p s m i x := by
  simp only [cite,imp_sat,ArForm.sat,put_sat,lt_sat,List.map_cons,List.map_nil,
    ArTerm.eval,List.getD_cons_succ,List.getD_cons_zero,read_sat,reason,rule,ne_eq]

theorem verify_sat (p : ArForm) (s m n : X) :
    (verify p).sat o [s,m,n] ↔ checked o p s m n := by
  simp only [verify,ArForm.sat,ball_sat,imp_sat,put_sat,List.map_cons,List.map_nil,
    ArTerm.eval,List.getD_cons_succ,List.getD_cons_zero,read_sat,cite_sat,checked]

end Code

/-- A unary bounded predicate. The input is the nested pair (s,(m,n)).
The components are explicitly bounded by the input. -/
def refutes (p : ArForm) : ArForm :=
  let tag := Code.pair (.var 2) (Code.pair (.var 1) (.var 0))
  .bex (.var 0) (.bex (.var 1) (.bex (.var 2)
    (.conj (.eq (.var 3) tag) (put [.var 2,.var 1,.var 0] (Code.verify p)))))

def pack {X : Type} (o : Operations X) (x y : X) : X :=
  let h := o.next (o.plus x y)
  o.plus (o.times h h) x

theorem refutes_sat {X : Type} [LinearOrder X] (o : Operations X) (p : ArForm) (z : X) :
    (refutes p).sat o [z] ↔ ∃ s, s ≤ z ∧ ∃ m, m ≤ z ∧ ∃ n, n ≤ z ∧
      z = pack o s (pack o m n) ∧ checked o p s m n := by
  simp only [refutes,ArForm.sat,Code.pair,put_sat,List.map_cons,List.map_nil,
    ArTerm.eval,List.getD_cons_succ,List.getD_cons_zero,Code.verify_sat,pack]

end Replay.Refutation
