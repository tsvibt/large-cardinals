module
public import Replay.RelayVariable
public import Replay.UniformAtoms
public import Replay.Parameters

@[expose] public section

/-! First-order syntax for variable-depth feedback. The board stays
fixed throughout a play. At the end of a round the section and policy
are quantified after the actual output words. -/
set_option autoImplicit false
namespace Replay.Host.Arith.Relay
open Host.Uniform (Spec)
open Arith.Uniform (specUp specEval eval_spec_up)
variable {X : Type} [LinearOrder X] {R : Probe X}
  (B : Binary R) (c : Empty → X) (ρ : ℕ → X)

/-- The section agrees with the board at the prefix of the output
through j, for every suffix address Y. -/
def sectionCode (N G u p : Tm Empty) : Fm Empty :=
  let addr := pair (.var 1) (.var 0)
  let board := pair (.key u.up.up (.next (.var 1))) addr
  .all (.imp (.lt (.var 0) N.up) (.all (.same p.up.up G.up.up addr board)))

@[simp] theorem eval_sectionCode (N G u p : Tm Empty) :
    Fm.eval B c ρ (sectionCode N G u p) ↔
      Host.Relay.sectionCode B (Tm.eval B c ρ N) (Tm.eval B c ρ G)
        (Tm.eval B c ρ u) (Tm.eval B c ρ p) := by
  simp only [sectionCode,Host.Relay.sectionCode,Fm.eval,Tm.eval,Tm.eval_up,push,eval_pair]

/-- From innermost to outermost, the new binders are r, b, t, A,
P, u, v. The row records the old policy a and the new output u. -/
def finish (U : Spec (Tm Empty)) (G V k : Tm Empty) (s : Record (Tm Empty))
    (p a w Z S : Tm Empty) : Fm Empty :=
  let out := Uniform.output (specUp (specUp U)) p.up.up a.up.up w.up.up Z.up.up (.var 1) (.var 0)
  let n := U.N.up.up.up.up.up.up.up
  let cap := U.cap.up.up.up.up.up.up.up
  let rec' := recordUp (recordUp (recordUp (recordUp (recordUp (recordUp (recordUp s))))))
  let mark := marked 0 n cap V.up.up.up.up.up.up.up k.up.up.up.up.up.up.up
    ⟨.var 2,.var 1,S.up.up.up.up.up.up.up,.var 0⟩
  let choice := sectionCode n G.up.up.up.up.up.up.up (.var 5) (.var 4)
  let close := Fm.conj choice (.conj (inspect 0 n cap rec' (.var 2))
    (.conj (old rec'.book (.var 1))
      (.conj (ticket 0 n cap (.var 1) (.var 4) (.var 3))
        (.conj (old rec'.rows (.var 0))
          (.conj (row 0 n cap (.var 0) a.up.up.up.up.up.up.up (.var 5)) mark)))))
  .all (.all (.imp out (.ex (.ex (.ex (.ex (.ex close)))))))

@[simp] theorem eval_finish (U : Spec (Tm Empty)) (G V k : Tm Empty) (s : Record (Tm Empty))
    (p a w Z S : Tm Empty) :
    Fm.eval B c ρ (finish U G V k s p a w Z S) ↔
      Host.Relay.Full.finish B (specEval B c ρ U) (Tm.eval B c ρ G)
        (Tm.eval B c ρ V) (Tm.eval B c ρ k) (recordEval B c ρ s)
        (Tm.eval B c ρ p) (Tm.eval B c ρ a) (Tm.eval B c ρ w)
        (Tm.eval B c ρ Z) (Tm.eval B c ρ S) := by
  simp only [finish,Host.Relay.Full.finish,Fm.eval,Tm.eval,Tm.eval_up,push,recordEval,recordUp,
    specEval,specUp,Uniform.eval_output,eval_sectionCode,eval_inspect,eval_old,eval_ticket,
    eval_row,eval_marked]

/-- Choose the new save table T before the next move x. Branch on
the side bit and parity of i. In the response the innermost
variables are Z', x and T. -/
def check (U : Spec (Tm Empty)) (G V k : Tm Empty) (s : Record (Tm Empty))
    (p a w C i Z S : Tm Empty) : Fm Empty :=
  let terminal := Fm.imp (.eq i U.D) (finish U G V k s p a w Z S)
  let store := Uniform.saved (specUp U) (.var 0) p.up a.up w.up i.up Z.up
  let own := Fm.same a.up i.up .zero .zero
  let resp := Fm.imp (Uniform.add (specUp (specUp (specUp U))) i.up.up.up Z.up.up.up (.var 1) (.var 0))
    (Uniform.node C.up.up.up (.next i.up.up.up) (.var 0) (.var 2))
  let moves := Fm.conj (.imp (.neg own) (.ex (.all resp))) (.imp own (.all (.all resp)))
  .conj terminal (.imp (.lt i U.D)
    (.ex (.conj (old S.up (.var 0)) (.conj store moves))))

@[simp] theorem eval_check (U : Spec (Tm Empty)) (G V k : Tm Empty) (s : Record (Tm Empty))
    (p a w C i Z S : Tm Empty) :
    Fm.eval B c ρ (check U G V k s p a w C i Z S) ↔
      Host.Relay.Full.check B (specEval B c ρ U)
        (Tm.eval B c ρ G) (Tm.eval B c ρ V) (Tm.eval B c ρ k) (recordEval B c ρ s)
        (Tm.eval B c ρ p) (Tm.eval B c ρ a)
        (Tm.eval B c ρ w) (Tm.eval B c ρ C) (Tm.eval B c ρ i)
        (Tm.eval B c ρ Z) (Tm.eval B c ρ S) := by
  simp only [check,Host.Relay.Full.check,Fm.eval,Tm.eval,Tm.eval_up,push,eval_finish,eval_old,
    Uniform.eval_saved,Uniform.eval_add,Uniform.eval_node,specEval,specUp,Ne]

/-- A single set C witnesses closure under the move rules. -/
def tail (U : Spec (Tm Empty)) (G V k : Tm Empty) (s : Record (Tm Empty))
    (p a w i Z S : Tm Empty) : Fm Empty :=
  let initial := Uniform.node (.var 0) i.up Z.up S.up
  let member' := Uniform.node (.var 3) (.var 2) (.var 1) (.var 0)
  let test := check (specUp (specUp (specUp (specUp U)))) G.up.up.up.up V.up.up.up.up k.up.up.up.up
    (recordUp (recordUp (recordUp (recordUp s)))) p.up.up.up.up
    a.up.up.up.up w.up.up.up.up (.var 3) (.var 2) (.var 1) (.var 0)
  .ex (.conj initial (.all (.all (.all (.imp member' test)))))

@[simp] theorem eval_tail (U : Spec (Tm Empty)) (G V k : Tm Empty) (s : Record (Tm Empty))
    (p a w i Z S : Tm Empty) :
    Fm.eval B c ρ (tail U G V k s p a w i Z S) ↔
      Host.Relay.Full.tail B (specEval B c ρ U)
        (Tm.eval B c ρ G) (Tm.eval B c ρ V) (Tm.eval B c ρ k) (recordEval B c ρ s)
        (Tm.eval B c ρ p) (Tm.eval B c ρ a)
        (Tm.eval B c ρ w) (Tm.eval B c ρ i) (Tm.eval B c ρ Z) (Tm.eval B c ρ S) := by
  simp only [tail,Host.Relay.Full.tail,Fm.eval,Tm.eval,Tm.eval_up,push,Uniform.eval_node,eval_check,
    eval_record_up,eval_spec_up]

/-- Either start from a ticket on the book or resume a saved prefix.
Both clauses read the same board G. -/
def step (U : Spec (Tm Empty)) (G V k : Tm Empty) (s : Record (Tm Empty)) : Fm Empty :=
  let U₃ := specUp (specUp (specUp U))
  let s₃ := recordUp (recordUp (recordUp s))
  let start := Fm.imp (ticket 0 U₃.N U₃.cap s₃.book (.var 2) (.var 1))
    (tail U₃ G.up.up.up V.up.up.up k.up.up.up s₃ (.var 2) (.var 1)
      (.var 0) .zero .zero s₃.saves)
  let U₅ := specUp (specUp U₃)
  let s₅ := recordUp (recordUp s₃)
  let resume := Fm.imp (.lt (.var 1) U₅.D) (.imp (Uniform.rep U₅ (.var 1) (.var 0))
    (.imp (Uniform.saved U₅ s₅.saves (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (tail U₅ G.up.up.up.up.up V.up.up.up.up.up k.up.up.up.up.up s₅
        (.var 4) (.var 3) (.var 2) (.var 1) (.var 0) s₅.saves)))
  .conj (.all (.all (.all start))) (.all (.all (.all (.all (.all resume)))))

@[simp] theorem eval_step (U : Spec (Tm Empty)) (G V k : Tm Empty) (s : Record (Tm Empty)) :
    Fm.eval B c ρ (step U G V k s) ↔
      Host.Relay.Full.step B (specEval B c ρ U) (Tm.eval B c ρ G) (Tm.eval B c ρ V)
        (Tm.eval B c ρ k) (recordEval B c ρ s) := by
  simp only [step,Host.Relay.Full.step,Fm.eval,Tm.eval,Tm.eval_up,push,eval_tail,eval_ticket,
    Uniform.eval_rep,Uniform.eval_saved,recordEval,recordUp,specEval,specUp]

/-- The book starts with a ticket for the section at the zero word. -/
def valid (N cap D L J H G K V : Tm Empty) : Fm Empty :=
  let U : Spec (Tm Empty) := ⟨N,cap,D,L,J,H⟩
  let n := N.up.up.up
  let c := cap.up.up.up
  let seed := Fm.conj (sectionCode n G.up.up.up .zero (.var 2))
    (.conj (ticket 0 n c (.var 0) (.var 2) (.var 1))
      (marked 0 n c V.up.up.up K.up.up.up ⟨K.up.up.up,.var 0,.zero,.zero⟩))
  let U₅ := specUp (specUp (specUp (specUp (specUp U))))
  let v := V.up.up.up.up.up
  let r : Record (Tm Empty) := ⟨.var 3,.var 2,.var 1,.var 0⟩
  let transition := Fm.imp (marked 0 U₅.N U₅.cap v (.next (.var 4)) r)
    (step U₅ G.up.up.up.up.up v (.var 4) r)
  .conj (Uniform.closed U) (.conj (.ex (.ex (.ex seed)))
    (.all (.all (.all (.all (.all transition))))))

@[simp] theorem eval_valid (N cap D L J H G K V : Tm Empty) :
    Fm.eval B c ρ (valid N cap D L J H G K V) ↔
      Host.Relay.Full.valid B ⟨Tm.eval B c ρ N,Tm.eval B c ρ cap,Tm.eval B c ρ D,
        Tm.eval B c ρ L,Tm.eval B c ρ J,Tm.eval B c ρ H⟩
          (Tm.eval B c ρ G) (Tm.eval B c ρ K) (Tm.eval B c ρ V) := by
  simp only [valid,Host.Relay.Full.valid,Fm.eval,Tm.eval,Tm.eval_up,push,eval_marked,eval_step,
    eval_sectionCode,eval_ticket,Uniform.eval_closed,recordEval,specEval,specUp]

/-- The capacity and certificate can depend on the board. -/
def win (D K N : Tm Empty) : Fm Empty :=
  let ok := valid N.up.up.up.up.up.up (.var 4) D.up.up.up.up.up.up
    (.var 3) (.var 2) (.var 1) (.var 5) K.up.up.up.up.up.up (.var 0)
  .all (.ex (.ex (.ex (.ex (.ex ok)))))

theorem eval_win (D K N : Tm Empty) :
    Fm.eval B Empty.elim ρ (win D K N) ↔
      Host.Relay.Full.win B (Tm.eval B Empty.elim ρ D) (Tm.eval B Empty.elim ρ K)
        (Tm.eval B Empty.elim ρ N) := by
  simp only [win,Host.Relay.Full.win,Fm.eval,eval_valid,Tm.eval_up,Tm.eval,push]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem test_arity : (win (.var 1) (.var 1) (.var 0)).arity = 2 := by decide +kernel

end Replay.Host.Arith.Relay
