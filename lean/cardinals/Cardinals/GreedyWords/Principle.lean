module

public import Cardinals.GreedyWords.Table
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace Cardinals.GreedyWords

open Finset
universe u
variable {α : Type u} {d m n : ℕ}

def Over (S : Finset α) (w : Word α d) : Prop := ∀ i, ofLex w i ∈ S

theorem Over.mono {R S : Finset α} {w : Word α d} (h : Over R w) (sub : R ⊆ S) :
    Over S w := fun i => sub (h i)

variable [LinearOrder α]

/-- Consecutive intervals, each with a least element. -/
structure Layout (α : Type u) [LinearOrder α] (m : ℕ) where
  color : α → Fin m
  mono : Monotone color
  base : Fin m → α
  tag : ∀ c, color (base c) = c
  least : ∀ x, base (color x) ≤ x

abbrev Stages (α : Type u) := ℕ → Finset α
abbrev Peaks (α : Type u) (m : ℕ) := ℕ → Fin m → α
abbrev Rows (α : Type u) (m : ℕ) := Fin m → ℕ → ℕ → α

/-- The previous stage is empty at zero. -/
def prev (X : Stages α) (i : ℕ) : Finset α :=
  if i = 0 then ∅ else X (i-1)

/-- Either use the row or, at position zero alone, leave a parameter unchanged. -/
def Moves (T : Table α) (a : α) (S : α → Prop) (Z : Finset α) (w v : Word α d) : Prop :=
  ∀ k, (S (ofLex w k) ∧ T a (ofLex w k) = some (ofLex v k)) ∨
    (k.val = 0 ∧ ofLex w k ∈ Z ∧ ofLex v k = ofLex w k)

variable [WellFoundedLT α]

structure Jump (B : Layout α m) (T : Table α) (s : Scan (Word α d))
    (a p q : α) (c : Fin m) (S : α → Prop) (Z V : Finset α) : Prop where
  total : ∀ x, S x → ∃ y ∈ V, T a x = some y
  fixes : ∀ x, S x → x < p → T a x = some x
  past : ∃ u v, T a p = some u ∧ T a q = some v ∧ q < u ∧ u ≤ v ∧ B.color v = c
  preserves : ∀ w v, Moves T a S Z w v → (s.kept w ↔ s.kept v)

structure Run (B : Layout α m) (T : Table α) (s : Scan (Word α d)) (n : ℕ)
    (X : Stages α) (b : Peaks α m) (A : Rows α m) : Prop where
  laws : Laws T
  full : ∀ w, Over (X n) w → w ∈ s.dict
  nested : ∀ {i j}, i ≤ j → j ≤ n → X i ⊆ X j
  start : ∀ c, B.base c ∈ X 0
  peak : ∀ i, i ≤ n → ∀ c, b i c ∈ X i ∧ B.color (b i c) = c ∧
    ∀ x ∈ X i, B.color x = c → x ≤ b i c
  rise : ∀ i j, i < j → j ≤ n → ∀ c, b i c < b j c
  prod : ∀ i, i < n → ∀ x ∈ X i, ∀ y ∈ X i, ∀ z, T x y = some z → z ∈ X (i+1)
  reps : ∀ i, i < n → ∀ w, Over (X i) w → Over (X (i+1)) (s.rep w)
  name : ∀ c i j, i < j → j < n → A c i j ∈ X (j+1)
  jump : ∀ c i j, i < j → j < n →
    Jump B T s (A c i j) (b i c) (b j c) c
      (fun x => x ∈ X (n-1) ∧ x ≤ b j c) (prev X i) (X n)

/-- The alphabet is exactly L. Its ambient well-order only supplies labels.
The whole graph and dictionary must be supported on L. -/
structure Witness (P : Test d) (n : ℕ) (L : Finset α) (B : Layout α m)
    (T : Table α) (D : Set (Word α d)) (X : Stages α) (b : Peaks α m)
    (A : Rows α m) : Prop extends Run B T (P.scan T D) n X b A where
  inside : X n ⊆ L
  graph : ∀ a x u, T a x = some u → a ∈ L ∧ x ∈ L ∧ u ∈ L
  words : ∀ w ∈ D, Over L w
  finite : D.Finite

def Solves (m n : ℕ) (P : Test d) (size : ℕ → Prop) : Prop :=
  ∃ (α : Type u) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (L : Finset α) (B : Layout α m), ∃ T D X b A,
    Witness P n L B T D X b A ∧ size L.card

def GW (m : ℕ) : Prop :=
  ∀ d (P : Test d) n, 2 ≤ n → Solves.{u} m n P (fun _ => True)

abbrev GW₂ := GW.{u} 2

def GWAll : Prop := ∀ m, 0 < m → GW.{u} m

end Cardinals.GreedyWords
