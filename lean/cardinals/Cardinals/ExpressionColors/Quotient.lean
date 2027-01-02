module

public import Cardinals.ExpressionColors.Contexts
public import Cardinals.ExpressionColors.Levels

/-! Part A §3. Take the quotient only after testing all contexts. -/
@[expose] public section
namespace Cardinals.ExpressionColors

def rankedOfTest {α : Type} {s : Nat} (e : α) (op : α → α → α) (level : α → Nat)
    (unit : ∀ x, op e x = x) (zero : ∀ x, op x e = e)
    (ld : ∀ x y z, op x (op y z) = op (op x y) (op x z))
    (bound : ∀ x, level x ≤ s) (top : ∀ x, level x = s ↔ x = e)
    (test : ∀ x y, op x (op x (op x y)) = e ↔ level x ≤ level y) : Ranked α s where
  e := e
  op := op
  unit_left := unit
  zero_right := zero
  ld := ld
  refl x := (test x x).mpr (Nat.le_refl _)
  trans := fun {x y z} h g => (test x z).mpr
    (Nat.le_trans ((test x y).mp h) ((test y z).mp g))
  total x y := (Nat.le_total (level x) (level y)).imp (test x y).mpr (test y x).mpr
  level := level
  bound := bound
  top := top
  test := test

variable {ι : Type} {s : Nat} {h : Term ι → Nat}

abbrev Classes (h : Term ι → Nat) := Quotient (contextSetoid h)

def val (h : Term ι → Nat) : Term ι → Classes h := Quotient.mk _

def product : Classes h → Classes h → Classes h :=
  Quotient.lift₂ (fun x y => val h (.mul x y)) (fun _ _ _ _ p q => Quotient.sound (Same.mul p q))

def color : Classes h → Nat := Quotient.lift h (fun _ _ p => Same.color p)

namespace Rules
variable (R : Rules s h)

include R in
theorem top_iff (x : Term ι) : h x = s ↔ val h x = val h .e :=
  ⟨fun hx => Quotient.sound (R.top_same hx R.top_e),
   fun eq => (congrArg color eq).trans R.top_e⟩

def algebra : Ranked (Classes h) s :=
  rankedOfTest (val h .e) product color
    (by rintro ⟨x⟩; exact Quotient.sound (R.unit x))
    (by rintro ⟨x⟩; exact Quotient.sound (R.zero x))
    (by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact Quotient.sound (R.ld x y z))
    (by rintro ⟨x⟩; exact R.bound x)
    (by rintro ⟨x⟩; exact R.top_iff x)
    (by rintro ⟨x⟩ ⟨y⟩; exact (R.top_iff (x.cube y)).symm.trans (R.test x y))

theorem eval_val (t : Term ι) :
    t.eval R.algebra.toTable (fun i => val h (.letter i)) = val h t := by
  induction t with
  | e | letter => rfl
  | mul x y ih jh => rw [Term.eval, ih, jh]; rfl

theorem generated :
    Function.Surjective (Term.eval R.algebra.toTable (fun i => val h (.letter i))) := by
  rintro ⟨t⟩
  exact ⟨t, R.eval_val t⟩

end Rules
end Cardinals.ExpressionColors
