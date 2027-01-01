module
public import Replay.Uniform
public import Replay.ArithmeticAtoms

@[expose] public section

/-! Syntax for the certificate with a host-valued word depth.
The depth and all auxiliary bitsets are ordinary number terms.
Variable binding shifts all six fields of the format together. -/
set_option autoImplicit false
namespace Replay.Host.Arith.Uniform
open Host.Uniform (Spec)
variable {X : Type} [LinearOrder X] {R : Probe X}
  (B : Binary R) (c : Empty → X) (ρ : ℕ → X)

def specEval (U : Spec (Tm Empty)) : Spec X :=
  ⟨Tm.eval B c ρ U.N, Tm.eval B c ρ U.cap, Tm.eval B c ρ U.D,
    Tm.eval B c ρ U.L, Tm.eval B c ρ U.J, Tm.eval B c ρ U.H⟩

def specUp (U : Spec (Tm Empty)) : Spec (Tm Empty) :=
  ⟨U.N.up, U.cap.up, U.D.up, U.L.up, U.J.up, U.H.up⟩

@[simp] theorem eval_spec_up (x : X) (U : Spec (Tm Empty)) :
    specEval B c (push x ρ) (specUp U) = specEval B c ρ U := by
  simp only [specUp, specEval, Tm.eval_up]


def rep (U : Spec (Tm Empty)) (i Z : Tm Empty) : Fm Empty :=
  .bit true U.L (pack [i,Z])

@[simp] theorem eval_rep (U : Spec (Tm Empty)) (i Z : Tm Empty) :
    Fm.eval B c ρ (rep U i Z) ↔
      Host.Uniform.rep B (specEval B c ρ U) (Tm.eval B c ρ i) (Tm.eval B c ρ Z) := Iff.rfl

def add (U : Spec (Tm Empty)) (i Z w Z' : Tm Empty) : Fm Empty :=
  .bit true U.J (pack [i,Z,.key w U.N,Z'])

@[simp] theorem eval_add (U : Spec (Tm Empty)) (i Z w Z' : Tm Empty) :
    Fm.eval B c ρ (add U i Z w Z') ↔
      Host.Uniform.add B (specEval B c ρ U) (Tm.eval B c ρ i) (Tm.eval B c ρ Z)
        (Tm.eval B c ρ w) (Tm.eval B c ρ Z') := Iff.rfl

def view (U : Spec (Tm Empty)) (i Z j Z' : Tm Empty) : Fm Empty :=
  .bit true U.H (pack [i,Z,j,Z'])

@[simp] theorem eval_view (U : Spec (Tm Empty)) (i Z j Z' : Tm Empty) :
    Fm.eval B c ρ (view U i Z j Z') ↔
      Host.Uniform.view B (specEval B c ρ U) (Tm.eval B c ρ i) (Tm.eval B c ρ Z)
        (Tm.eval B c ρ j) (Tm.eval B c ρ Z') := Iff.rfl

/-- The three prefix tables include the empty prefix and are closed
under cons. The induction clauses use variables x,Z,i, then Z',w or Z',j. -/
def closed (U : Spec (Tm Empty)) : Fm Empty :=
  let W := specUp U
  let Y := specUp (specUp W)
  let T := specUp (specUp Y)
  let init := add W .zero .zero (.var 0) (pair (.key (.var 0) W.N) .zero)
  let base := Fm.imp (.lt (.var 0) W.N) (view W .zero .zero (.var 0) .zero)
  let r := Fm.imp (rep Y (.var 2) (.var 1))
    (rep Y (.next (.var 2)) (pair (.key (.var 0) Y.N) (.var 1)))
  let prefix' := pair (.key (.var 2) T.N) (.var 3)
  let a := Fm.imp (add T (.var 4) (.var 3) (.var 1) (.var 0))
    (add T (.next (.var 4)) prefix' (.var 1) (pair (.key (.var 2) T.N) (.var 0)))
  let v := Fm.imp (view T (.var 4) (.var 3) (.var 1) (.var 0))
    (view T (.next (.var 4)) prefix' (.var 1) (pair (.key (.var 2) (.next (.var 1))) (.var 0)))
  let step := Fm.imp (.lt (.var 2) Y.D) (.conj r (.conj (.all (.all a)) (.all (.all v))))
  .conj (rep U .zero .zero)
    (.conj (.all init) (.conj (.all base) (.all (.all (.all step)))))

@[simp] theorem eval_closed (U : Spec (Tm Empty)) :
    Fm.eval B c ρ (closed U) ↔ Host.Uniform.closed B (specEval B c ρ U) := by
  simp only [closed, Host.Uniform.closed, Fm.eval, Tm.eval, Tm.eval_up, push, eval_rep,
    eval_add, eval_view, eval_pair, specEval, specUp]

def saved (U : Spec (Tm Empty)) (S p a w i Z : Tm Empty) : Fm Empty :=
  .bit true S (pair i (pair (.key p U.cap) (pair (.key a U.cap) (pair (.key w U.N) Z))))

@[simp] theorem eval_saved (U : Spec (Tm Empty)) (S p a w i Z : Tm Empty) :
    Fm.eval B c ρ (saved U S p a w i Z) ↔
      Host.Uniform.saved B (specEval B c ρ U) (Tm.eval B c ρ S) (Tm.eval B c ρ p)
        (Tm.eval B c ρ a) (Tm.eval B c ρ w) (Tm.eval B c ρ i) (Tm.eval B c ρ Z) := Iff.rfl

def node (C i Z S : Tm Empty) : Fm Empty :=
  .bit true C (pack [i,Z,S])

@[simp] theorem eval_node (C i Z S : Tm Empty) :
    Fm.eval B c ρ (node C i Z S) ↔
      Host.Uniform.node R (Tm.eval B c ρ C) (Tm.eval B c ρ i)
        (Tm.eval B c ρ Z) (Tm.eval B c ρ S) := Iff.rfl

/-- The side bit fixes both the strategy address and the order
of the first two words. The rest of the address is read from H. -/
def outputFor (b : Bool) (U : Spec (Tm Empty)) (p a w Z v u : Tm Empty) : Fm Empty :=
  let x := if b then v else w
  let y := if b then w else v
  let move := Fm.same v.up a.up (.var 0) (.key w.up (if b then .var 0 else .next (.var 0)))
  let seen := view (specUp (specUp U)) U.D.up.up Z.up.up (.var 1) (.var 0)
  let addr := pair (.var 1) (pair (.key x.up.up (.next (.var 1)))
    (pair (.key y.up.up (.next (.var 1))) (.var 0)))
  .conj (.all (.imp (.lt (.var 0) U.N.up) move))
    (.all (.imp (.lt (.var 0) U.N.up)
      (.ex (.conj seen (.same u.up.up p.up.up (.var 1) addr)))))

def output (U : Spec (Tm Empty)) (p a w Z v u : Tm Empty) : Fm Empty :=
  .conj (.imp (.bit true a .zero) (outputFor true U p a w Z v u))
    (.imp (.bit false a .zero) (outputFor false U p a w Z v u))

@[simp] theorem eval_output (U : Spec (Tm Empty)) (p a w Z v u : Tm Empty) :
    Fm.eval B c ρ (output U p a w Z v u) ↔
      Host.Uniform.output B (specEval B c ρ U)
        (Tm.eval B c ρ p) (Tm.eval B c ρ a) (Tm.eval B c ρ w) (Tm.eval B c ρ Z)
        (Tm.eval B c ρ v) (Tm.eval B c ρ u) := by
  cases h : R.digit (Tm.eval B c ρ a) R.ops.base <;>
    simp only [output,outputFor,Host.Uniform.output,Binary.move,Fm.eval,Tm.eval,Tm.eval_up,push,h,
      specEval,specUp,eval_view,eval_pair,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      true_implies,false_implies,and_true,true_and]

/-- Freeze the save field and extend the cut, book and rows. Only
the output check accesses the prefix tables. -/
def finish (U : Spec (Tm Empty)) (V k : Tm Empty) (s : Record (Tm Empty))
    (P A p a w Z S : Tm Empty) : Fm Empty :=
  let out := output (specUp (specUp U)) p.up.up a.up.up w.up.up Z.up.up (.var 1) (.var 0)
  let n := U.N.up.up.up.up.up
  let c := U.cap.up.up.up.up.up
  let rec' := recordUp (recordUp (recordUp (recordUp (recordUp s))))
  let mark := marked 0 n c V.up.up.up.up.up k.up.up.up.up.up
    ⟨.var 2,.var 1,S.up.up.up.up.up,.var 0⟩
  let close := Fm.conj (inspect 0 n c rec' (.var 2))
    (.conj (old rec'.book (.var 1))
      (.conj (ticket 0 n c (.var 1) P.up.up.up.up.up A.up.up.up.up.up)
        (.conj (old rec'.rows (.var 0))
          (.conj (row 0 n c (.var 0) a.up.up.up.up.up (.var 3)) mark))))
  .all (.all (.imp out (.ex (.ex (.ex close)))))

@[simp] theorem eval_finish (U : Spec (Tm Empty)) (V k : Tm Empty) (s : Record (Tm Empty))
    (P A p a w Z S : Tm Empty) :
    Fm.eval B c ρ (finish U V k s P A p a w Z S) ↔
      Host.Uniform.finish B (specEval B c ρ U)
        (Tm.eval B c ρ V) (Tm.eval B c ρ k) (recordEval B c ρ s)
        (Tm.eval B c ρ P) (Tm.eval B c ρ A) (Tm.eval B c ρ p) (Tm.eval B c ρ a)
        (Tm.eval B c ρ w) (Tm.eval B c ρ Z) (Tm.eval B c ρ S) := by
  simp only [finish,Host.Uniform.finish,Fm.eval,Tm.eval,Tm.eval_up,push,recordEval,recordUp,
    specEval,specUp,eval_output,eval_inspect,eval_old,eval_ticket,eval_row,eval_marked]

end Replay.Host.Arith.Uniform
