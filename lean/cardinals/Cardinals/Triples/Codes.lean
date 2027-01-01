module

public import Cardinals.Triples.Basic
public import Foundation.FirstOrder.Arithmetic.R0.Representation
public import Foundation.FirstOrder.Arithmetic.HFS.Basic

/-! Bounded formulas for a table. The carrier is an internal finite set of label
numbers. The operation is an array of rows, marks are another array. Zero-default
lookup is total on all codes and all table laws are checked on the decoded values. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code
open IsMapping
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem get_le (g x : V) : zget g x ≤ g := by
  by_cases h : IsMapping g ∧ x ∈ domain g
  · exact (lt_of_mem_rng (h.1.zget_mem h.2)).le
  · rw [zget_prop_not (not_and_or.mp h)]
    simp

def op (g x y : V) : V := zget (zget g x) y

theorem op_le (g x y : V) : op g x y ≤ g :=
  le_trans (get_le _ _) (get_le _ _)

def opDef : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “z g x y. ∃ row <⁺ g, !zgetDef row g x ∧ !zgetDef z row y”

instance op_defined : 𝚺ᴬ₀-Function₃ (op : V → V → V → V) via opDef :=
  .mk fun v ↦ by simp [opDef, op, get_le]

/-- True selects four iterates for Q. False selects three for F. -/
def exponent (q : Bool) : ℕ := if q then 4 else 3

def cmp (q : Bool) (g e x y : V) : Prop :=
  (op g x)^[exponent q] y = e

def cmpDef (q : Bool) : 𝚺ᴬ₀.Semisentence 4 :=
  if q then .mkSigma
    “g e x y. ∃ a <⁺ g, !opDef a g x y ∧ ∃ b <⁺ g, !opDef b g x a ∧
      ∃ c <⁺ g, !opDef c g x b ∧ !opDef e g x c”
  else .mkSigma
    “g e x y. ∃ a <⁺ g, !opDef a g x y ∧ ∃ b <⁺ g, !opDef b g x a ∧ !opDef e g x b”

instance cmp_defined (q : Bool) :
    𝚺ᴬ₀.Defined (V := V) (fun v ↦ cmp q (v 0) (v 1) (v 2) (v 3)) (cmpDef q) :=
  .mk fun v ↦ by
    cases q <;> simp [cmpDef, op_le, cmp, exponent, Function.iterate_succ_apply, eq_comm (a := v 1)]

def ties (q : Bool) (g e x y : V) : Prop := cmp q g e x y ∧ cmp q g e y x

def tiesDef (q : Bool) : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “g e x y. !(cmpDef q) g e x y ∧ !(cmpDef q) g e y x”

instance ties_defined (q : Bool) :
    𝚺ᴬ₀.Defined (V := V) (fun v ↦ ties q (v 0) (v 1) (v 2) (v 3)) (tiesDef q) :=
  .mk fun v ↦ by simp [tiesDef, ties]

def LD (g x y z : V) : Prop :=
  op g x (op g y z) = op g (op g x y) (op g x z)

def ldDef : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “g x y z. ∃ a <⁺ g, !opDef a g y z ∧ ∃ b <⁺ g, !opDef b g x y ∧
    ∃ c <⁺ g, !opDef c g x z ∧ ∃ d <⁺ g, !opDef d g x a ∧ !opDef d g b c”

instance ld_defined : 𝚺ᴬ₀.Defined (V := V)
    (fun v ↦ LD (v 0) (v 1) (v 2) (v 3)) ldDef :=
  .mk fun v ↦ by simp [ldDef, LD, op_le]; exact eq_comm

def Valid (q : Bool) (g e s : V) : Prop :=
  e ∈ s ∧ (∀ x ∈ s, x = op g e x ∧ e = op g x e ∧ cmp q g e x x) ∧
  (∀ x ∈ s, ∀ y ∈ s, op g x y ∈ s ∧ (cmp q g e x y ∨ cmp q g e y x)) ∧
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, LD g x y z ∧ (cmp q g e x y → cmp q g e y z → cmp q g e x z)

def validDef (q : Bool) : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “g e s. e ∈ s ∧ (∀ x ∈' s, !opDef x g e x ∧ !opDef e g x e ∧ !(cmpDef q) g e x x) ∧
   (∀ x ∈' s, ∀ y ∈' s, (∃ a <⁺ g, !opDef a g x y ∧ a ∈ s) ∧
      (!(cmpDef q) g e x y ∨ !(cmpDef q) g e y x)) ∧
   ∀ x ∈' s, ∀ y ∈' s, ∀ z ∈' s, !ldDef g x y z ∧
     (!(cmpDef q) g e x y → !(cmpDef q) g e y z → !(cmpDef q) g e x z)”

instance valid_defined (q : Bool) :
    𝚺ᴬ₀.Defined (V := V) (fun v ↦ Valid q (v 0) (v 1) (v 2)) (validDef q) :=
  .mk fun v ↦ by simp [validDef, Valid, op_le]

def Marks (q : Bool) (g e s m k : V) : Prop :=
  (∀ i < k, zget m i ∈ s ∧ ¬cmp q g e e (zget m i)) ∧
  ∀ i < k, ∀ j < k, i < j → ¬cmp q g e (zget m j) (zget m i)

def marksDef (q : Bool) : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “g e s m k.
    (∀ i < k, ∃ a <⁺ m, !zgetDef a m i ∧ a ∈ s ∧ ¬!(cmpDef q) g e e a) ∧
    ∀ i < k, ∀ j < k, i < j → ∃ a <⁺ m, !zgetDef a m i ∧
      ∃ b <⁺ m, !zgetDef b m j ∧ ¬!(cmpDef q) g e b a”

instance marks_defined (q : Bool) :
    𝚺ᴬ₀.Defined (V := V) (fun v ↦ Marks q (v 0) (v 1) (v 2) (v 3) (v 4)) (marksDef q) :=
  .mk fun v ↦ by simp [marksDef, Marks, get_le]

def Triple (q : Bool) (g e m x i j k : V) : Prop :=
  ties q g e x (zget m i) ∧ ties q g e (op g x x) (zget m j) ∧
  ties q g e (op g x (op g x x)) (zget m k)

def tripleDef (q : Bool) : 𝚺ᴬ₀.Semisentence 7 := .mkSigma
  “g e m x i j k.
    (∃ a <⁺ m, !zgetDef a m i ∧ !(tiesDef q) g e x a) ∧
    (∃ b <⁺ m, !zgetDef b m j ∧ ∃ y <⁺ g, !opDef y g x x ∧ !(tiesDef q) g e y b) ∧
    (∃ c <⁺ m, !zgetDef c m k ∧ ∃ y <⁺ g, !opDef y g x x ∧
      ∃ z <⁺ g, !opDef z g x y ∧ !(tiesDef q) g e z c)”

instance triple_defined (q : Bool) :
    𝚺ᴬ₀.Defined (V := V)
      (fun v ↦ Triple q (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (tripleDef q) :=
  .mk fun v ↦ by simp [tripleDef, Triple, op_le, get_le]

def Fourth (q : Bool) (g e s x c d : V) : Prop :=
  if q then ties true g e (op g x (op g x (op g x x))) d
  else ∀ y ∈ s, ¬cmp false g e c y → ¬cmp false g e d (op g x y)

def fourthDef (q : Bool) : 𝚺ᴬ₀.Semisentence 6 :=
  if q then .mkSigma
    “g e s x c d. ∃ a <⁺ g, !opDef a g x x ∧ ∃ b <⁺ g, !opDef b g x a ∧
       ∃ z <⁺ g, !opDef z g x b ∧ !(tiesDef true) g e z d”
  else .mkSigma
    “g e s x c d. ∀ y ∈' s, ¬!(cmpDef false) g e c y →
       ∃ z <⁺ g, !opDef z g x y ∧ ¬!(cmpDef false) g e d z”

instance fourth_defined (q : Bool) :
    𝚺ᴬ₀.Defined (V := V)
      (fun v ↦ Fourth q (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) (fourthDef q) :=
  .mk fun v ↦ by cases q <;> simp [fourthDef, Fourth, op_le]

def TripleRule (g e s m n : V) : Prop :=
  ∀ i < n, ∀ j < n, ∀ k < n, i < j → j < k → ∃ x ∈ s, Triple false g e m x i j k

def triplesDef : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “g e s m n. ∀ i < n, ∀ j < n, ∀ k < n, i < j → j < k →
    ∃ x ∈' s, !(tripleDef false) g e m x i j k”

instance triples_defined : 𝚺ᴬ₀.Defined (V := V)
    (fun v ↦ TripleRule (v 0) (v 1) (v 2) (v 3) (v 4)) triplesDef :=
  .mk fun v ↦ by simp [triplesDef, TripleRule]

def Quads (q : Bool) (g e s m n : V) : Prop :=
  ∀ i < n, ∀ j < n, ∀ k < n, ∀ l < n, i < j → j < k → k < l →
    ∃ x ∈ s, Triple q g e m x i j k ∧ Fourth q g e s x (zget m k) (zget m l)

def quadsDef (q : Bool) : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “g e s m n. ∀ i < n, ∀ j < n, ∀ k < n, ∀ l < n, i < j → j < k → k < l →
    ∃ x ∈' s, !(tripleDef q) g e m x i j k ∧
      ∃ c <⁺ m, !zgetDef c m k ∧ ∃ d <⁺ m, !zgetDef d m l ∧ !(fourthDef q) g e s x c d”

instance quads_defined (q : Bool) : 𝚺ᴬ₀.Defined (V := V)
    (fun v ↦ Quads q (v 0) (v 1) (v 2) (v 3) (v 4)) (quadsDef q) :=
  .mk fun v ↦ by simp [quadsDef, Quads, get_le]

def Data (q : Bool) (g e s m n : V) : Prop :=
  Valid q g e s ∧ Marks q g e s m n ∧ (if q then True else TripleRule g e s m n) ∧ Quads q g e s m n

def dataDef (q : Bool) : 𝚺ᴬ₀.Semisentence 5 :=
  if q then .mkSigma
    “g e s m n. !(validDef true) g e s ∧ !(marksDef true) g e s m n ∧ !(quadsDef true) g e s m n”
  else .mkSigma
    “g e s m n. !(validDef false) g e s ∧ !(marksDef false) g e s m n ∧
      !triplesDef g e s m n ∧ !(quadsDef false) g e s m n”

instance data_defined (q : Bool) : 𝚺ᴬ₀.Defined (V := V)
    (fun v ↦ Data q (v 0) (v 1) (v 2) (v 3) (v 4)) (dataDef q) :=
  .mk fun v ↦ by cases q <;> simp [dataDef, Data]

/-- w bounds codes for the operation, identity, carrier and marked representatives. -/
def Check (q : Bool) (n w : V) : Prop :=
  ∃ g < w, ∃ e < w, ∃ s < w, ∃ m < w, Data q g e s m n

def checkDef (q : Bool) : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “w n. ∃ g < w, ∃ e < w, ∃ s < w, ∃ m < w, !(dataDef q) g e s m n”

instance check_defined (q : Bool) :
    𝚺ᴬ₀.Defined (V := V) (fun v ↦ Check q (v 1) (v 0)) (checkDef q) :=
  .mk fun v ↦ by simp [checkDef, Check]

end Cardinals.Triples.Code
end
