module
public import Replay.Vocabulary

@[expose] public section

/-! One-sorted first-order syntax for the arithmetic host. Variables
are de Bruijn indices. Parameters are separate and never shifted.
Use the empty parameter type for the arithmetic sentences. -/
set_option autoImplicit false
namespace Replay.Host.Arith

inductive Tm (P : Type)
  | var (i : ℕ)
  | param (p : P)
  | zero
  | next (a : Tm P)
  | add (a b : Tm P)
  | mul (a b : Tm P)
  | power (a : Tm P)
  | key (a b : Tm P)
  | dec (a b : Tm P)

inductive Fm (P : Type)
  | lt (a b : Tm P)
  | eq (a b : Tm P)
  | bit (b : Bool) (w i : Tm P)
  | same (w v i j : Tm P)
  | neg (p : Fm P)
  | conj (p q : Fm P)
  | imp (p q : Fm P)
  | all (p : Fm P)
  | ex (p : Fm P)

variable {P X : Type} [LinearOrder X] {R : Probe X}

def push (x : X) (ρ : ℕ → X) : ℕ → X
  | 0 => x
  | i+1 => ρ i

def Tm.eval (B : Binary R) (c : P → X) (ρ : ℕ → X) : Tm P → X
  | .var i => ρ i
  | .param p => c p
  | .zero => R.ops.base
  | .next a => R.ops.next (eval B c ρ a)
  | .add a b => R.ops.plus (eval B c ρ a) (eval B c ρ b)
  | .mul a b => R.ops.times (eval B c ρ a) (eval B c ρ b)
  | .power a => R.exp (eval B c ρ a)
  | .key a b => B.key (eval B c ρ a) (eval B c ρ b)
  | .dec a b => R.dec (eval B c ρ a) (eval B c ρ b)

def Fm.eval (B : Binary R) (c : P → X) (ρ : ℕ → X) : Fm P → Prop
  | .lt a b => a.eval B c ρ < b.eval B c ρ
  | .eq a b => a.eval B c ρ = b.eval B c ρ
  | .bit b w i => R.digit (w.eval B c ρ) (i.eval B c ρ) = b
  | .same w v i j => R.digit (w.eval B c ρ) (i.eval B c ρ) =
      R.digit (v.eval B c ρ) (j.eval B c ρ)
  | .neg p => ¬ eval B c ρ p
  | .conj p q => eval B c ρ p ∧ eval B c ρ q
  | .imp p q => eval B c ρ p → eval B c ρ q
  | .all p => ∀ x, eval B c (push x ρ) p
  | .ex p => ∃ x, eval B c (push x ρ) p

def Tm.up : Tm P → Tm P
  | .var i => .var (i+1)
  | .param p => .param p
  | .zero => .zero
  | .next a => .next a.up
  | .add a b => .add a.up b.up
  | .mul a b => .mul a.up b.up
  | .power a => .power a.up
  | .key a b => .key a.up b.up
  | .dec a b => .dec a.up b.up

@[simp] theorem Tm.eval_up (B : Binary R) (c : P → X) (ρ : ℕ → X) (x : X) (t : Tm P) :
    t.up.eval B c (push x ρ) = t.eval B c ρ := by
  induction t <;> simp_all only [up,eval,push]

end Replay.Host.Arith
