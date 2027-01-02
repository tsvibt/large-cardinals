module

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Order.RelIso.Basic

/-! The order before the extra endpoint. Lexicographic products here have the
outer (left) coordinate most significant, so each right factor is repeated
once per element of the left factor. -/

@[expose] public section
namespace Cardinals.FourthMark

namespace DST

/-- ω² · k runs. -/
abbrev Run (k : ℕ) := Fin k ×ₗ ℕ ×ₗ ℕ

/-- ω · (ω² · k) = ω² · (ω · k) stages. -/
abbrev Index (k : ℕ) := Run k ×ₗ ℕ

theorem index_wellFounded (k : ℕ) : WellFounded ((· < ·) : Index k → Index k → Prop) := by
  have : WellFoundedLT (Fin k) := InvImage.wf Fin.val Nat.lt_wfRel.wf
  exact wellFounded_lt

end DST

open DST

/-- The increasing, one-based tuples, before any parity padding. -/
@[ext] structure Quad (k : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  pos : 0 < a
  bound : a ≤ k
  ab : a < b
  bc : b < c
  cd : c < d

namespace Quad

variable {k : ℕ}

def Earlier (p q : Quad k) :=
  p.a < q.a ∨ p.a = q.a ∧ (p.b < q.b ∨ p.b = q.b ∧
    (p.c < q.c ∨ p.c = q.c ∧ p.d < q.d))

def first (r : Run k) := (ofLex r).1.val + 1
def second (r : Run k) := first r + (ofLex (ofLex r).2).1 + 1
def third (r : Run k) := second r + (ofLex (ofLex r).2).2 + 1

def unpack (i : Index k) : Quad k where
  a := first (ofLex i).1
  b := second (ofLex i).1
  c := third (ofLex i).1
  d := third (ofLex i).1 + 1 + (ofLex i).2
  pos := Nat.succ_pos _
  bound := (ofLex (ofLex i).1).1.isLt
  ab := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  bc := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  cd := Nat.le_add_right _ _

def gaps (p : Quad k) : Index k :=
  toLex (toLex (⟨p.a - 1,by have := p.bound; have := p.pos; omega⟩,
    toLex (p.b - p.a - 1,p.c - p.b - 1)),p.d - p.c - 1)

theorem unpack_gaps (p : Quad k) : unpack p.gaps = p := by
  have := p.pos
  have := p.ab
  have := p.bc
  have := p.cd
  apply Quad.ext <;> simp only [unpack,gaps,third,second,first,ofLex_toLex] <;> omega

theorem gaps_unpack (i : Index k) : (unpack i).gaps = i := by
  apply ofLex.injective
  apply Prod.ext
  · apply ofLex.injective
    apply Prod.ext
    · apply Fin.ext
      simp [gaps,unpack,first]
    apply ofLex.injective
    apply Prod.ext <;> simp only [gaps,unpack,third,second,first,ofLex_toLex] <;> omega
  simp only [gaps,unpack,ofLex_toLex]
  omega

theorem earlier_iff (i j : Index k) : (unpack i).Earlier (unpack j) ↔ i < j := by
  have eq {α β : Type} (a b : α ×ₗ β) :
      a = b ↔ (ofLex a).1 = (ofLex b).1 ∧ (ofLex a).2 = (ofLex b).2 :=
    ofLex.injective.eq_iff.symm.trans Prod.ext_iff
  simp only [Earlier,unpack,third,second,first,Prod.Lex.lt_iff,eq,Fin.lt_def,Fin.ext_iff]
  omega

/-- An explicit isomorphism of strict orders, including all possible gaps. -/
def gapIso (k : ℕ) : ((· < ·) : Index k → Index k → Prop) ≃r (@Earlier k) where
  toFun := unpack
  invFun := gaps
  left_inv := gaps_unpack
  right_inv := unpack_gaps
  map_rel_iff' := earlier_iff _ _

end Quad
end Cardinals.FourthMark
