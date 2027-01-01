module
public import Replay.UniformAtoms

@[expose] public section

/-! First-order verification of a strategy at variable depth.
Only number variables are bound. Word tuples and sets of tail nodes
are accessed through the tables supplied as terms. -/
set_option autoImplicit false
namespace Replay.Host.Arith.Uniform
open Host.Uniform (Spec)
variable {X : Type} [LinearOrder X] {R : Probe X}
  (B : Binary R) (c : Empty → X) (ρ : ℕ → X)

/-- Choose the new save table T before the next move x. Branch on
the side bit and parity of i. In the response the innermost
variables are Z', x and T. -/
def check (U : Spec (Tm Empty)) (V k : Tm Empty) (s : Record (Tm Empty))
    (P A p a w C i Z S : Tm Empty) : Fm Empty :=
  let terminal := Fm.imp (.eq i U.D) (finish U V k s P A p a w Z S)
  let store := saved (specUp U) (.var 0) p.up a.up w.up i.up Z.up
  let own := Fm.same a.up i.up .zero .zero
  let resp := Fm.imp (add (specUp (specUp (specUp U))) i.up.up.up Z.up.up.up (.var 1) (.var 0))
    (node C.up.up.up (.next i.up.up.up) (.var 0) (.var 2))
  let moves := Fm.conj (.imp (.neg own) (.ex (.all resp))) (.imp own (.all (.all resp)))
  .conj terminal (.imp (.lt i U.D)
    (.ex (.conj (old S.up (.var 0)) (.conj store moves))))

@[simp] theorem eval_check (U : Spec (Tm Empty)) (V k : Tm Empty) (s : Record (Tm Empty))
    (P A p a w C i Z S : Tm Empty) :
    Fm.eval B c ρ (check U V k s P A p a w C i Z S) ↔
      Host.Uniform.check B (specEval B c ρ U)
        (Tm.eval B c ρ V) (Tm.eval B c ρ k) (recordEval B c ρ s)
        (Tm.eval B c ρ P) (Tm.eval B c ρ A) (Tm.eval B c ρ p) (Tm.eval B c ρ a)
        (Tm.eval B c ρ w) (Tm.eval B c ρ C) (Tm.eval B c ρ i)
        (Tm.eval B c ρ Z) (Tm.eval B c ρ S) := by
  simp only [check,Host.Uniform.check,Fm.eval,Tm.eval,Tm.eval_up,push,eval_finish,eval_old,
    eval_saved,eval_add,eval_node,specEval,specUp,Ne]

/-- A single set C witnesses closure under the move rules. -/
def tail (U : Spec (Tm Empty)) (V k : Tm Empty) (s : Record (Tm Empty))
    (P A p a w i Z S : Tm Empty) : Fm Empty :=
  let initial := node (.var 0) i.up Z.up S.up
  let member' := node (.var 3) (.var 2) (.var 1) (.var 0)
  let test := check (specUp (specUp (specUp (specUp U)))) V.up.up.up.up k.up.up.up.up
    (recordUp (recordUp (recordUp (recordUp s)))) P.up.up.up.up A.up.up.up.up p.up.up.up.up
    a.up.up.up.up w.up.up.up.up (.var 3) (.var 2) (.var 1) (.var 0)
  .ex (.conj initial (.all (.all (.all (.imp member' test)))))

@[simp] theorem eval_tail (U : Spec (Tm Empty)) (V k : Tm Empty) (s : Record (Tm Empty))
    (P A p a w i Z S : Tm Empty) :
    Fm.eval B c ρ (tail U V k s P A p a w i Z S) ↔
      Host.Uniform.tail B (specEval B c ρ U)
        (Tm.eval B c ρ V) (Tm.eval B c ρ k) (recordEval B c ρ s)
        (Tm.eval B c ρ P) (Tm.eval B c ρ A) (Tm.eval B c ρ p) (Tm.eval B c ρ a)
        (Tm.eval B c ρ w) (Tm.eval B c ρ i) (Tm.eval B c ρ Z) (Tm.eval B c ρ S) := by
  simp only [tail,Host.Uniform.tail,Fm.eval,Tm.eval,Tm.eval_up,push,eval_node,eval_check,
    eval_record_up,eval_spec_up]

/-- The third branch quantifies the stored boundary i and its code Z,
in addition to the older registration and opponent word. -/
def step (U : Spec (Tm Empty)) (V k : Tm Empty) (s : Record (Tm Empty)) : Fm Empty :=
  let U₃ := specUp (specUp (specUp U))
  let s₃ := recordUp (recordUp (recordUp s))
  let fresh := tail U₃ V.up.up.up k.up.up.up s₃ (.var 2) (.var 1) (.var 2) (.var 1)
    (.var 0) .zero .zero s₃.saves
  let U₅ := specUp (specUp U₃)
  let s₅ := recordUp (recordUp s₃)
  let older := Fm.imp (ticket 0 U₅.N U₅.cap s₅.book (.var 2) (.var 1))
    (tail U₅ V.up.up.up.up.up k.up.up.up.up.up s₅ (.var 4) (.var 3) (.var 2) (.var 1)
      (.var 0) .zero .zero s₅.saves)
  let U₇ := specUp (specUp U₅)
  let s₇ := recordUp (recordUp s₅)
  let resume := Fm.imp (.lt (.var 1) U₇.D) (.imp (rep U₇ (.var 1) (.var 0))
    (.imp (saved U₇ s₇.saves (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))
      (tail U₇ V.up.up.up.up.up.up.up k.up.up.up.up.up.up.up s₇
        (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0) s₇.saves)))
  .all (.ex (.conj (.all fresh)
    (.conj (.all (.all (.all older))) (.all (.all (.all (.all (.all resume))))))))

@[simp] theorem eval_step (U : Spec (Tm Empty)) (V k : Tm Empty) (s : Record (Tm Empty)) :
    Fm.eval B c ρ (step U V k s) ↔
      Host.Uniform.step B (specEval B c ρ U) (Tm.eval B c ρ V) (Tm.eval B c ρ k)
        (recordEval B c ρ s) := by
  simp only [step,Host.Uniform.step,Fm.eval,Tm.eval,Tm.eval_up,push,eval_tail,eval_ticket,
    eval_rep,eval_saved,recordEval,recordUp,specEval,specUp]

/-- One formula for every depth D. The three prefix tables L,J,H
are checked once, outside the universal transition check. -/
def valid (N cap D L J H K V : Tm Empty) : Fm Empty :=
  let U : Spec (Tm Empty) := ⟨N,cap,D,L,J,H⟩
  let U₅ := specUp (specUp (specUp (specUp (specUp U))))
  let v := V.up.up.up.up.up
  let r : Record (Tm Empty) := ⟨.var 3,.var 2,.var 1,.var 0⟩
  let transition := Fm.imp (marked 0 U₅.N U₅.cap v (.next (.var 4)) r) (step U₅ v (.var 4) r)
  .conj (closed U) (.conj (marked 0 N cap V K ⟨K,.zero,.zero,.zero⟩)
    (.all (.all (.all (.all (.all transition))))))

@[simp] theorem eval_valid (N cap D L J H K V : Tm Empty) :
    Fm.eval B c ρ (valid N cap D L J H K V) ↔
      Host.Uniform.valid B ⟨Tm.eval B c ρ N,Tm.eval B c ρ cap,Tm.eval B c ρ D,
        Tm.eval B c ρ L,Tm.eval B c ρ J,Tm.eval B c ρ H⟩ (Tm.eval B c ρ K) (Tm.eval B c ρ V) := by
  simp only [valid,Host.Uniform.valid,Fm.eval,Tm.eval,Tm.eval_up,push,eval_marked,eval_step,
    eval_closed,recordEval,specEval,specUp]

end Replay.Host.Arith.Uniform
