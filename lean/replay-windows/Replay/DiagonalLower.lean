module
public import Replay.DiagonalCompress
public import Replay.DiagonalSentence
public import Replay.UniformClosure
public import Replay.UniformCountermodel

@[expose] public section

/-! Exact diagonal registration. No certificates at smaller depths
are needed. Only the first d moves are relevant to a given proof. -/
set_option autoImplicit false
namespace Replay.Host
open Logic Product.Family

namespace Diagonal
variable {X : Type} [LinearOrder X] [Countable X] {R : Probe X} {B : Binary R} {K N : X}

theorem diagonal_cuts (h : R.Laws) (ind : Arith.Scheme B) (big : h.fuel.Large K)
    (win : Uniform.win B K K N) (d : ℕ) :
    ∃ (I : X → Prop) (C : R.Cut I), I K ∧ (∀ j, I j → j < N) ∧
      ∀ p, TheoryAt d p → ∀ ns ss, C.model.eval p ns ss := by
  obtain ⟨cap,L,J,H,V,hv⟩ := win
  have hd : Format.num R d ≤ K := by rw [Uniform.num_eq h]; exact (big d).le
  exact cut h ind hd big hv

end Diagonal

namespace Arith.Diagonal

variable (φ : ArForm) (hp : Two.Provable Theory φ.piTwo)
include hp

/-- The point of the countermodel construction is that the only
budget to treat in this argument exceeds every standard numeral.
In particular it exceeds the depth chosen from the derivation. -/
theorem quantitative (r s : ℕ) :
    ∃ m, Derivable (eventuallyAbove m (bound r s φ)) := by
  obtain ⟨d,hd⟩ := proof_depth hp
  apply threshold
  intro Y ord count A C laws ind K big
  rw [eval_bound]
  intro N ht a ha
  obtain ⟨I,M,hk,hn,hm⟩ := Host.Diagonal.diagonal_cuts laws ind big ht d
  obtain ⟨b,hb⟩ := M.model.transfer M.inclusion φ hd hm a ⟨_,M.tower_mem hk r⟩ ha
  exact ⟨b.val,hn _ (M.tower_mem b.property s),hb⟩

/-- A single sufficiently late success works even for an input
outside the standard part. -/
theorem often_lower : Derivable (.imp often (total φ)) := by
  obtain ⟨m,proof⟩ := quantitative φ hp 0 0
  apply complete
  intro Y ord count A C laws ind
  rw [Fm.eval,eval_often,eval_total]
  intro hw a
  obtain ⟨K,hk,N,_,ht⟩ := hw (max a (laws.fuel.numeral m))
  have h := proof.sound C laws ind
  rw [eventuallyAbove,Fm.eval] at h
  specialize h K
  rw [Fm.eval,eval_above C laws,eval_bound] at h
  obtain ⟨b,_,hb⟩ := h (lt_of_le_of_lt (le_max_right _ _) hk) N ht a
    ((le_max_left _ _).trans hk.le)
  exact ⟨b,hb⟩

theorem every_lower : Derivable (.imp every (total φ)) := by
  apply complete
  intro Y ord count A C laws ind
  have h := (often_lower φ hp).sound C laws ind
  rw [Fm.eval,eval_often] at h
  rw [Fm.eval,eval_every]
  intro hw
  apply h
  intro a
  have ha : a < A.ops.next a := Binary.current laws _
  exact ⟨_,ha,hw _ ((laws.basic.least _).trans_lt ha)⟩

end Arith.Diagonal

namespace PA
open Arith

/-- One challenge at depth exactly equal to the budget. -/
def diagonal : Fm Empty := translate Arith.Diagonal.every

/-- Request success only at cofinally many budgets. -/
def diagonalOften : Fm Empty := translate Arith.Diagonal.often

theorem diagonal_closed : Pure diagonal ∧ diagonal.arity = 0 :=
  ⟨pure_translate _,Nat.eq_zero_of_le_zero
    ((arity_translate _).trans Arith.Diagonal.every_closed.le)⟩

theorem diagonalOften_closed : Pure diagonalOften ∧ diagonalOften.arity = 0 :=
  ⟨pure_translate _,Nat.eq_zero_of_le_zero
    ((arity_translate _).trans Arith.Diagonal.often_closed.le)⟩

variable (φ : ArForm) (hp : Two.Provable Theory φ.piTwo)
include hp

theorem diagonalOften_lower : Derivable (.imp diagonalOften (total φ)) :=
  transfer_imp (pure_total φ) (Arith.Diagonal.often_lower φ hp)

theorem diagonal_lower : Derivable (.imp diagonal (total φ)) :=
  transfer_imp (pure_total φ) (Arith.Diagonal.every_lower φ hp)

/-- No existence premise. Every sufficiently late certified horizon
bounds the witnesses. Both heights are external and arbitrary. -/
theorem diagonal_bound (r s : ℕ) :
    ∃ m, Derivable (translate (eventuallyAbove m (Arith.Diagonal.bound r s φ))) := by
  obtain ⟨m,proof⟩ := Arith.Diagonal.quantitative φ hp r s
  exact ⟨m,(translate_iff _).mpr proof⟩

end PA
end Replay.Host
