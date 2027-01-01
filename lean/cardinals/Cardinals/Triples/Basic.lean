module

public import Mathlib.Logic.Function.Iterate

/-! F and Q on labels. No quotient, finiteness assumption or numbering of the levels. -/
@[expose] public section
namespace Cardinals.Triples

universe u

structure Table (α : Type u) (r : ℕ) where
  e : α
  op : α → α → α
  unit_left : ∀ x, op e x = x
  zero_right : ∀ x, op x e = e
  ld : ∀ x y z, op x (op y z) = op (op x y) (op x z)
  refl : ∀ x, (op x)^[r] x = e
  trans : ∀ {x y z}, (op x)^[r] y = e → (op y)^[r] z = e → (op x)^[r] z = e
  total : ∀ x y, (op x)^[r] y = e ∨ (op y)^[r] x = e

namespace Table
variable {α : Type u} {r : ℕ} (T : Table α r)

def le (x y : α) : Prop := (T.op x)^[r] y = T.e
def lt (x y : α) : Prop := ¬ T.le y x
def tie (x y : α) : Prop := T.le x y ∧ T.le y x
def three (x a b c : α) : Prop :=
  T.tie x a ∧ T.tie (T.op x x) b ∧ T.tie (T.op x (T.op x x)) c
def four (x a b c d : α) : Prop :=
  T.three x a b c ∧ T.tie (T.op x (T.op x (T.op x x))) d
def live (x c d : α) : Prop := ∀ y, T.lt y c → T.lt (T.op x y) d

variable {ι : Type*} [LT ι]

def Marked (m : ι → α) : Prop :=
  (∀ i, T.lt (m i) T.e) ∧ ∀ i j, i < j → T.lt (m i) (m j)

def IsQ (m : ι → α) : Prop :=
  T.Marked m ∧ ∀ i j k l, i < j → j < k → k < l → ∃ x, T.four x (m i) (m j) (m k) (m l)

def IsF (m : ι → α) : Prop :=
  T.Marked m ∧
  (∀ i j k, i < j → j < k → ∃ x, T.three x (m i) (m j) (m k)) ∧
  ∀ i j k l, i < j → j < k → k < l →
    ∃ x, T.three x (m i) (m j) (m k) ∧ T.live x (m k) (m l)

end Table
end Cardinals.Triples
