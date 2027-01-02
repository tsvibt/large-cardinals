module

public import Cardinals.ExpressionColors.Terms
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Fin.Basic

/-! The FC alphabet and marks in Part A §1. A letter is a four-element set
of indices. Its increasing enumeration fixes the four roles in (C3). -/
@[expose] public section
namespace Cardinals.ExpressionColors

abbrev Quad (k : Nat) := ↥((Finset.univ : Finset (Fin k)).powersetCard 4)

variable {k s : Nat}

theorem card_quad (k : Nat) : Fintype.card (Quad k) = k.choose 4 := by
  rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

def idx (q : Quad k) : Fin 4 ↪o Fin k :=
  q.val.orderEmbOfFin (Finset.mem_powersetCard.mp q.property).2

theorem quad_exists {a b c d : Fin k} (ab : a < b) (bc : b < c) (cd : c < d) :
    ∃ q : Quad k, idx q 0 = a ∧ idx q 1 = b ∧ idx q 2 = c ∧ idx q 3 = d := by
  let f (i : Fin 4) : Fin k := match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => d
  have mono : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl
    · exact ab
    · exact bc
    · exact cd
  let S := Finset.univ.image f
  have card : S.card = 4 := (Finset.card_image_of_injective _ mono.injective).trans
    (Finset.card_fin 4)
  let q : Quad k := ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card⟩⟩
  have eq : f = ⇑(idx q) := Finset.orderEmbOfFin_unique card
    (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) mono
  exact ⟨q, (congrFun eq 0).symm, (congrFun eq 1).symm,
    (congrFun eq 2).symm, (congrFun eq 3).symm⟩

structure Marks (k s : Nat) where
  c : Fin k → Nat
  inc : StrictMono c
  below : ∀ i, c i < s

abbrev Expr (k : Nat) := Term (Quad k)

def LetterRule (M : Marks k s) (h : Expr k → Nat) (q : Quad k) (y : Expr k) : Prop :=
  let x := Term.letter q
  h x = M.c (idx q 0) ∧ h (x.mul x) = M.c (idx q 1) ∧
  h (x.mul (x.mul x)) = M.c (idx q 2) ∧
  (h y < M.c (idx q 2) → h (x.mul y) < M.c (idx q 3))

def Global (M : Marks k s) : Prop :=
  ∃ h : Expr k → Nat, Rules s h ∧ ∀ q y, LetterRule M h q y

def F (k : Nat) : Prop :=
  ∃ n, ∃ T : Triples.Table (Fin n) 3, ∃ marks : Fin k → Fin n, T.IsF marks

def BoundedF (k b : Nat) : Prop :=
  ∃ n ≤ b, ∃ T : Triples.Table (Fin n) 3, ∃ marks : Fin k → Fin n, T.IsF marks

theorem BoundedF.forget {b} : BoundedF k b → F k :=
  fun ⟨n, _, h⟩ => ⟨n, h⟩

end Cardinals.ExpressionColors
