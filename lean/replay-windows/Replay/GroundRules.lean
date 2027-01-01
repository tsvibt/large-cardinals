module
public import Replay.Propositional
public import Replay.GroundTerms

@[expose] public section

/-! Ground proof rules. A stack represents values for the free variables,
zero beyond the stack. The atoms for subformulas are propositional
abbreviations governed by the truth clauses below. Each rule is one
finite propositional formula. No semantic oracle is used by a proof. -/
set_option autoImplicit false
namespace Replay.Host.Ground
open Arith

inductive Atom
  | le (x y : G)
  | bit (w i : G)
  | sat (p : Fm Empty) (xs : List G)

abbrev Clause := PropForm Atom
def le (x y : G) : Clause := .atom (.le x y)
def eqv (x y : G) : Clause := .conj (le x y) (le y x)
def bit (x y : G) : Clause := .atom (.bit x y)
def sat (p : Fm Empty) (xs : List G) : Clause := .atom (.sat p xs)

def subst (xs : List G) : Tm Empty → G
  | .var i => xs.getD i .zero
  | .param p => p.elim
  | .zero => .zero
  | .next t => .next (subst xs t)
  | .add t u => .add (subst xs t) (subst xs u)
  | .mul t u => .mul (subst xs t) (subst xs u)
  | .power t => .power (subst xs t)
  | .key t u => .key (subst xs t) (subst xs u)
  | .dec t u => .dec (subst xs t) (subst xs u)

def readBit (b : Bool) (w i : G) : Clause :=
  if b then bit w i else .neg (bit w i)

/-- A total preorder on names, congruence of the language, ordinary
Tarski clauses with a fresh witness function for each quantified formula,
and the induction schema with a Skolem term for a failed step. -/
inductive Rule : Clause → Prop
  | refl (x) : Rule (le x x)
  | trans (x y z) : Rule (.imp (le x y) (.imp (le y z) (le x z)))
  | total (x y) : Rule (.imp (.neg (le x y)) (le y x))
  | next (x y) : Rule (.imp (eqv x y) (eqv (.next x) (.next y)))
  | power (x y) : Rule (.imp (eqv x y) (eqv (.power x) (.power y)))
  | add (x y u v) : Rule (.imp (eqv x u) (.imp (eqv y v) (eqv (.add x y) (.add u v))))
  | mul (x y u v) : Rule (.imp (eqv x u) (.imp (eqv y v) (eqv (.mul x y) (.mul u v))))
  | key (x y u v) : Rule (.imp (eqv x u) (.imp (eqv y v) (eqv (.key x y) (.key u v))))
  | dec (x y u v) : Rule (.imp (eqv x u) (.imp (eqv y v) (eqv (.dec x y) (.dec u v))))
  | digits (x y u v) : Rule (.imp (eqv x u) (.imp (eqv y v) (.iff (bit x y) (bit u v))))
  | lt (t u xs) : Rule (.iff (sat (.lt t u) xs) (.neg (le (subst xs u) (subst xs t))))
  | eq (t u xs) : Rule (.iff (sat (.eq t u) xs) (eqv (subst xs t) (subst xs u)))
  | digit (b t u xs) : Rule (.iff (sat (.bit b t u) xs) (readBit b (subst xs t) (subst xs u)))
  | same (t u i j xs) : Rule (.iff (sat (.same t u i j) xs)
      (.iff (bit (subst xs t) (subst xs i)) (bit (subst xs u) (subst xs j))))
  | neg (p xs) : Rule (.iff (sat (.neg p) xs) (.neg (sat p xs)))
  | conj (p q xs) : Rule (.iff (sat (.conj p q) xs) (.conj (sat p xs) (sat q xs)))
  | imp (p q xs) : Rule (.iff (sat (.imp p q) xs) (.imp (sat p xs) (sat q xs)))
  | inst (p xs t) : Rule (.imp (sat (.all p) xs) (sat p (t :: xs)))
  | fail (p xs) : Rule (.imp (sat p (.fail p xs :: xs)) (sat (.all p) xs))
  | intro (p xs t) : Rule (.imp (sat p (t :: xs)) (sat (.ex p) xs))
  | pick (p xs) : Rule (.imp (sat (.ex p) xs) (sat p (.pick p xs :: xs)))
  | induction (p xs t) : Rule (.imp (sat p (.zero :: xs))
      (.imp (.imp (sat p (.bad p xs :: xs)) (sat p (.next (.bad p xs) :: xs)))
        (sat p (t :: xs))))

def Valid (v : Atom → Prop) := ∀ f, Rule f → f.eval v

end Replay.Host.Ground
