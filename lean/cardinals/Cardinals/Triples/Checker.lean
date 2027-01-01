module

public import Cardinals.Triples.Standard
public import Mathlib.Order.Preorder.Finite

/-! Direct executable tests on finite arrays, independent of arithmetic graph codes. -/
@[expose] public section
namespace Cardinals.Triples

namespace Table
variable {α : Type*} {r : ℕ} (T : Table α r)

/-- At a nonminimal level it suffices to check the greatest preceding
level. The representative can be an unmarked label. -/
theorem predecessor [Finite α] {b c : α} (bc : T.lt b c) :
    ∃ p, T.lt p c ∧ (∀ z, T.lt z c → T.le z p) ∧
      ∀ x d, T.live x c d ↔ T.lt (T.op x p) d := by
  let down (p : α) := {x | T.le x p}
  let S := {p | T.lt p c}
  obtain ⟨p,hp,h⟩ := (Set.toFinite S).exists_maximalFor down S ⟨b,bc⟩
  have greatest (z : α) (hz : T.lt z c) : T.le z p := by
    rcases T.total z p with a | a
    · exact a
    have sub : down z ⊆ down p := h (show z ∈ S from hz) (fun _ hx => T.le_trans hx a)
    exact sub (T.le_refl z)
  exact ⟨p,hp,greatest,fun x d => ⟨fun l => l p hp,fun l z hz =>
    T.lt_of_le_of_lt ((T.left_end x).le (greatest z hz)) l⟩⟩

end Table

namespace Checker
variable {k n : ℕ}

structure Input (k n : ℕ) where
  e : Fin k
  op : Fin k → Fin k → Fin k
  marks : Fin n → Fin k

variable (a : Input k n) (q : Bool)

def le (x y : Fin k) := (a.op x)^[Code.exponent q] y = a.e
def tie (x y : Fin k) := le a q x y ∧ le a q y x
def lt (x y : Fin k) := ¬ le a q y x

def laws : Prop :=
  (∀ x, a.op a.e x = x) ∧ (∀ x, a.op x a.e = a.e) ∧
  (∀ x y z, a.op x (a.op y z) = a.op (a.op x y) (a.op x z)) ∧
  (∀ x, le a q x x) ∧ (∀ x y z, le a q x y → le a q y z → le a q x z) ∧
  (∀ x y, le a q x y ∨ le a q y x)

def triple (x : Fin k) (i j t : Fin n) : Prop :=
  tie a q x (a.marks i) ∧ tie a q (a.op x x) (a.marks j) ∧
  tie a q (a.op x (a.op x x)) (a.marks t)

def pattern : Prop :=
  ((∀ i, lt a q (a.marks i) a.e) ∧
    (∀ i j, i < j → lt a q (a.marks i) (a.marks j))) ∧
  ((if q then True else ∀ i j t, i < j → j < t → ∃ x, triple a q x i j t) ∧
  ∀ i j t l, i < j → j < t → t < l → ∃ x, triple a q x i j t ∧
    (if q then tie a q (a.op x (a.op x (a.op x x))) (a.marks l)
    else ∀ y, lt a q y (a.marks t) → lt a q (a.op x y) (a.marks l)))

instance : Decidable (laws a q) := by unfold laws le; infer_instance
set_option synthInstance.maxSize 1024 in
instance : Decidable (pattern a q) := by
  cases q <;> simp only [pattern, triple, lt, tie, le, Bool.false_eq_true, ↓reduceIte] <;>
    infer_instance

/-- Raw table validation. False selects F and true selects Q. -/
def check : Bool := decide (laws a q ∧ pattern a q)

def table (h : laws a q) : Table (Fin k) (Code.exponent q) where
  e := a.e
  op := a.op
  unit_left := h.1
  zero_right := h.2.1
  ld := h.2.2.1
  refl := h.2.2.2.1
  trans := h.2.2.2.2.1 _ _ _
  total := h.2.2.2.2.2

theorem on_table (T : Table (Fin k) (Code.exponent q)) (p : Fin n → Fin k) :
    pattern ⟨T.e,T.op,p⟩ q ↔ Code.Spec q T p := by
  cases q
  · exact Iff.rfl
  · simp only [pattern, ↓reduceIte, true_and]
    exact Iff.rfl

theorem correct : check a q = true ↔
    ∃ T : Table (Fin k) (Code.exponent q), T.e = a.e ∧ T.op = a.op ∧ Code.Spec q T a.marks := by
  rw [check,decide_eq_true_eq]
  constructor
  · rintro ⟨h,p⟩
    exact ⟨table a q h,rfl,rfl,(on_table q (table a q h) a.marks).mp p⟩
  · rintro ⟨T,he,ho,p⟩
    have eq : a = ⟨T.e,T.op,a.marks⟩ := by rw [he,ho]
    rw [eq]
    exact ⟨⟨T.unit_left,T.zero_right,T.ld,T.refl,fun _ _ _ => T.trans,T.total⟩,
      (on_table q T a.marks).mpr p⟩

/-- The two Π₂ sentences have exactly the same standard witnesses by size
as this direct test, even though their internal graph codes are different. -/
theorem standard_iff (q : Bool) :
    (Code.problem q).Total ↔ ∀ n, ∃ k, ∃ a : Input k n, check a q = true := by
  constructor
  · intro h n
    obtain ⟨k,T,p,hp⟩ := (Code.standard q n).mp (h n)
    exact ⟨k,⟨T.e,T.op,p⟩,(correct _ _).mpr ⟨T,rfl,rfl,hp⟩⟩
  · intro h n
    obtain ⟨k,a,ha⟩ := h n
    obtain ⟨T,_,_,t⟩ := (correct a q).mp ha
    exact (Code.standard q n).mpr ⟨k,T,a.marks,t⟩

end Checker
end Cardinals.Triples
