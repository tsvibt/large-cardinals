module
public import Replay.Peano
public import Mathlib.Algebra.Order.Ring.Defs

@[expose] public section

/-! First-order induction in the language of ordered semirings. The
terms here use only parameters, bound variables, addition and multiplication. -/
set_option autoImplicit false
namespace Replay.Host.PA

class Discrete (X : Type) [CommSemiring X] [LinearOrder X] extends
    IsBotZeroClass X, ExistsAddOfLE X where
  step : ∀ x y : X, x+1 ≤ y ↔ x < y

variable {X : Type} [CommSemiring X] [LinearOrder X]

theorem succ_le [Discrete X] (x y : X) : x+1 ≤ y ↔ x < y := Discrete.step x y

inductive Term (X : Type) [CommSemiring X] : {V : Type} → [Frame X V] → (V → X) → Prop
  | input : Term X (fun x : X => x)
  | const {V : Type} [Frame X V] (c : X) : Term X (fun _ : V => c)
  | top {V : Type} [Frame X V] : Term X (fun z : X × V => z.1)
  | lift {V : Type} [Frame X V] {f : V → X} : Term X f → Term X (fun z : X × V => f z.2)
  | add {V : Type} [Frame X V] {f g : V → X} : Term X f → Term X g → Term X (fun z => f z + g z)
  | mul {V : Type} [Frame X V] {f g : V → X} : Term X f → Term X g → Term X (fun z => f z * g z)

inductive Form (X : Type) [CommSemiring X] [LinearOrder X] : {V : Type} → [Frame X V] → (V → Prop) → Prop
  | lt {V : Type} [Frame X V] {f g : V → X} : Term X f → Term X g → Form X (fun z => f z < g z)
  | le {V : Type} [Frame X V] {f g : V → X} : Term X f → Term X g → Form X (fun z => f z ≤ g z)
  | eq {V : Type} [Frame X V] {f g : V → X} : Term X f → Term X g → Form X (fun z => f z = g z)
  | neg {V : Type} [Frame X V] {p : V → Prop} : Form X p → Form X (fun z => ¬ p z)
  | conj {V : Type} [Frame X V] {p q : V → Prop} : Form X p → Form X q → Form X (fun z => p z ∧ q z)
  | disj {V : Type} [Frame X V] {p q : V → Prop} : Form X p → Form X q → Form X (fun z => p z ∨ q z)
  | imp {V : Type} [Frame X V] {p q : V → Prop} : Form X p → Form X q → Form X (fun z => p z → q z)
  | all {V : Type} [Frame X V] {p : X → V → Prop} : Form X (fun z : X × V => p z.1 z.2) →
      Form X (fun z => ∀ x, p x z)
  | ex {V : Type} [Frame X V] {p : X → V → Prop} : Form X (fun z : X × V => p z.1 z.2) →
      Form X (fun z => ∃ x, p x z)

def Induction (X : Type) [CommSemiring X] [LinearOrder X] : Prop :=
  ∀ p : X → Prop, Form X p → p 0 → (∀ i, p i → p (i+1)) → ∀ i, p i

structure Powers (X : Type) [CommSemiring X] [LinearOrder X] where
  exp : X → X
  zero : exp 0 = 1
  step : ∀ i, exp (i+1) = exp i + exp i
  form : ∀ {V : Type} [Frame X V] {i y : V → X},
    Term X i → Term X y → Form X (fun z => exp (i z) = y z)

def Rem (x m r : X) := r < m ∧ ∃ q, x = q*m+r

def Beta (a b i r : X) := Rem a ((i+1)*b+1) r

variable {V : Type} [Frame X V]

theorem rem_form {x m r : V → X} (hx : Term X x) (hm : Term X m) (hr : Term X r) :
    Form X (fun z => Rem (x z) (m z) (r z)) :=
  .conj (.lt hr hm) (.ex (.eq hx.lift (.add (.mul .top hm.lift) hr.lift)))

theorem beta_form {a b i r : V → X} (ha : Term X a) (hb : Term X b)
    (hi : Term X i) (hr : Term X r) : Form X (fun z => Beta (a z) (b z) (i z) (r z)) :=
  rem_form ha (.add (.mul (.add hi (.const 1)) hb) (.const 1)) hr

variable [IsStrictOrderedRing X] [Discrete X]

omit [IsStrictOrderedRing X] in
theorem rem_exists (ind : Induction X) (x : X) {m : X} (hm : 0 < m) : ∃ r, Rem x m r := by
  refine ind (fun y => ∃ r, Rem y m r)
    (.ex (rem_form (.lift .input) (.const m) .top)) ⟨0,hm,0,by simp⟩ ?_ x
  rintro i ⟨r,hr,q,rfl⟩
  rcases ((succ_le _ _).mpr hr).eq_or_lt with e|l
  · exact ⟨0,hm,q+1,by rw [add_assoc,e,add_mul,one_mul,add_zero]⟩
  exact ⟨r+1,l,q,add_assoc _ _ _⟩

theorem Rem.unique {x m r s : X} (hr : Rem x m r) (hs : Rem x m s) : r = s := by
  obtain ⟨hr,q,hq⟩ := hr
  obtain ⟨hs,p,hp⟩ := hs
  have aux (i j u v : X) (h : i*m+u = j*m+v) (hu : u < m) : j ≤ i := by
    apply le_of_not_gt
    intro e
    have h' : i*m + u < j*m := calc
      _ < i*m + m := add_lt_add_right hu _
      _ = (i+1)*m := by rw [add_mul,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((succ_le _ _).mpr e) zero_le
    rw [h] at h'
    exact not_lt_of_ge (by simpa only [add_zero] using add_le_add_right (show (0 : X) ≤ v from zero_le) (j*m)) h'
  have e := hq.symm.trans hp
  have p_eq := le_antisymm (aux _ _ _ _ e hr) (aux _ _ _ _ e.symm hs)
  subst p
  exact add_left_cancel e

end Replay.Host.PA
