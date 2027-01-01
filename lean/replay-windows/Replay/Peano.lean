module
public import Replay.Syntax

@[expose] public section

/-! First-order induction with parameters in an arbitrary host.
Only the free input, bound variables, constants and the listed functions
can be used. No induction for the external cut predicate is assumed. -/
set_option autoImplicit false
namespace Replay.Host
variable {X : Type} [LinearOrder X]

/-- Free variables are fed by the head of a valuation. A common
tail supplies parameters. Extending a context adds one bound variable. -/
class Frame (X V : Type) where
  read : (ℕ → X) → V → ℕ → X
  tail : ∀ i, ∃ j, ∀ (ρ : ℕ → X) (v : V), read ρ v j = ρ i

instance (X : Type) : Frame X X where
  read ρ x := Arith.push x ρ
  tail i := ⟨i+1,fun _ _ => rfl⟩

instance (X V : Type) [f : Frame X V] : Frame X (X × V) where
  read ρ z := Arith.push z.1 (f.read ρ z.2)
  tail i := by
    obtain ⟨j,hj⟩ := f.tail i
    exact ⟨j+1,fun ρ z => hj ρ z.2⟩

namespace Binary
variable {R : Probe X}

inductive Term (B : Binary R) : {V : Type} → [Frame X V] → (V → X) → Prop
  | input : Term B (fun x : X => x)
  | const {V : Type} [Frame X V] (c : X) : Term B (fun _ : V => c)
  | top {V : Type} [Frame X V] : Term B (fun z : X × V => z.1)
  | lift {V : Type} [Frame X V] {f : V → X} : Term B f → Term B (fun z : X × V => f z.2)
  | next {V : Type} [Frame X V] {f : V → X} : Term B f → Term B (fun z => R.ops.next (f z))
  | add {V : Type} [Frame X V] {f g : V → X} : Term B f → Term B g → Term B (fun z => R.ops.plus (f z) (g z))
  | mul {V : Type} [Frame X V] {f g : V → X} : Term B f → Term B g → Term B (fun z => R.ops.times (f z) (g z))
  | power {V : Type} [Frame X V] {f : V → X} : Term B f → Term B (fun z => R.exp (f z))
  | key {V : Type} [Frame X V] {f g : V → X} : Term B f → Term B g → Term B (fun z => B.key (f z) (g z))
  | dec {V : Type} [Frame X V] {f g : V → X} : Term B f → Term B g → Term B (fun z => R.dec (f z) (g z))

inductive Form (B : Binary R) : {V : Type} → [Frame X V] → (V → Prop) → Prop
  | lt {V : Type} [Frame X V] {f g : V → X} : B.Term f → B.Term g → Form B (fun z => f z < g z)
  | eq {V : Type} [Frame X V] {f g : V → X} : B.Term f → B.Term g → Form B (fun z => f z = g z)
  | bit {V : Type} [Frame X V] {f g : V → X} (b : Bool) : B.Term f → B.Term g →
      Form B (fun z => R.digit (f z) (g z) = b)
  | same {V : Type} [Frame X V] {f g i j : V → X} : B.Term f → B.Term g → B.Term i → B.Term j →
      Form B (fun z => R.digit (f z) (i z) = R.digit (g z) (j z))
  | neg {V : Type} [Frame X V] {p : V → Prop} : Form B p → Form B (fun z => ¬ p z)
  | conj {V : Type} [Frame X V] {p q : V → Prop} : Form B p → Form B q → Form B (fun z => p z ∧ q z)
  | imp {V : Type} [Frame X V] {p q : V → Prop} : Form B p → Form B q → Form B (fun z => p z → q z)
  | all {V : Type} [Frame X V] {p : X → V → Prop} : Form B (fun z : X × V => p z.1 z.2) →
      Form B (fun z => ∀ x, p x z)
  | ex {V : Type} [Frame X V] {p : X → V → Prop} : Form B (fun z : X × V => p z.1 z.2) →
      Form B (fun z => ∃ x, p x z)

def Induction (B : Binary R) : Prop :=
  ∀ p : X → Prop, B.Form p → p R.ops.base → (∀ i, p i → p (R.ops.next i)) → ∀ i, p i

end Binary
end Replay.Host
