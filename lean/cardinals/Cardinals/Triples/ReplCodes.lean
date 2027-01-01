module

public import Cardinals.Triples.WireLower

/-!
# The exact open Replacement formula on the bounded interpretation
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Matrix

variable {Dom : V → Prop}
variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}
variable {t : V}

open Cardinals.Triples.Reflection FFL.FirstOrder.SetTheory

private theorem mem01_code : (⌜mem01⌝ : V) =
    qqRel 2 1 ?[qqBvar 0,qqBvar 1] := by
  change qqRel ((2 : ℕ) : V) ((1 : ℕ) : V) ?[qqBvar ((0 : ℕ) : V),qqBvar ((1 : ℕ) : V)] = _
  simp

private theorem mem03_code : (⌜mem03⌝ : V) =
    qqRel 2 1 ?[qqBvar 0,qqBvar 3] := by
  change qqRel ((2 : ℕ) : V) ((1 : ℕ) : V) ?[qqBvar ((0 : ℕ) : V),qqBvar ((3 : ℕ) : V)] = _
  simp

private theorem eq01_code : (⌜eq01⌝ : V) =
    qqRel 2 0 ?[qqBvar 0,qqBvar 1] := by
  change qqRel ((2 : ℕ) : V) ((0 : ℕ) : V) ?[qqBvar ((0 : ℕ) : V),qqBvar ((1 : ℕ) : V)] = _
  simp

private theorem swap_code : (swap : V) = ?[qqBvar 1,qqBvar 0] := by
  rw [swap,vecCode,← Semiterm.quote_eq_encode']
  change (?[qqBvar ((1 : ℕ) : V),qqBvar ((0 : ℕ) : V)] : V) = _
  simp

private theorem here_code : (here : V) = ?[qqBvar 0,qqBvar 1] := by
  rw [Reflection.here,vecCode,← Semiterm.quote_eq_encode']
  change (?[qqBvar ((0 : ℕ) : V),qqBvar ((1 : ℕ) : V)] : V) = _
  simp

private theorem there_code : (there : V) = ?[qqBvar 0,qqBvar 2] := by
  rw [there,vecCode,← Semiterm.quote_eq_encode']
  change (?[qqBvar ((0 : ℕ) : V),qqBvar ((2 : ℕ) : V)] : V) = _
  simp

private theorem twoInFour_code : (twoInFour : V) = ?[qqBvar 0,qqBvar 1] := by
  rw [twoInFour,vecCode,← Semiterm.quote_eq_encode']
  change (?[qqBvar ((0 : ℕ) : V),qqBvar ((1 : ℕ) : V)] : V) = _
  simp


def flipArgs (t : V) := subst ℒₛₑₜ ?[qqBvar 1,qqBvar 0] t
def atArgs (t i j : V) := subst ℒₛₑₜ ?[qqBvar i,qqBvar j] t
def sameOut : V := qqRel 2 0 ?[qqBvar 0,qqBvar 1]
def checkOther (t : V) := imp ℒₛₑₜ (atArgs (flipArgs t) 0 2) sameOut
def checkOne (t : V) := qqAnd (atArgs (flipArgs t) 0 1) (qqAll (checkOther t))
def hasInput (t : V) := qqAnd (edgeAt 0 3) (atArgs t 0 1)
def rangeTest (t : V) := equivCode (edgeAt 0 1) (qqExs (hasInput t))
def rangeCode (t : V) := qqAll (qqExs (qqAll (rangeTest t)))

theorem one_eq (t : V) : uniqueCode t = qqAll (qqExs (checkOne t)) := by
  unfold uniqueCode
  rw [swap_code,here_code,there_code,eq01_code]
  rfl

theorem replacement_eq (t : V) : replCode t = imp ℒₛₑₜ (uniqueCode t) (rangeCode t) := by
  rw [replCode,mem01_code,mem03_code,twoInFour_code]
  rfl

theorem addr3 (x y z w I : V) :
    zget (prepend x (prepend y (prepend z (prepend w I)))) 3 = w := by
  rw [show (3 : V) = 0+1+1+1 by norm_num,tl_addr,tl_addr,tl_addr,hd_addr]

theorem Truth.atArgs_iff (sat : Truth N E S Dom) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (a : t+2 ≤ N) (hi : i < n) (hj : j < n) (b : atArgs t i j+n ≤ N)
    (free : ∀ k, zget J (k+n) = zget I k) :
    S (atArgs t i j) n J ↔ S t 2 (prepend (zget J i) (prepend (zget J j) I)) := by
  refine sat.substitute ?_ (.inl ?_) (terms_at hi hj) sf a b
  · intro k hk
    have h : k = 0 ∨ k = 1 := by
      rcases zero_or_succ k with rfl|⟨u,rfl⟩
      · exact .inl rfl
      have u0 : u = 0 := by simpa [show (2 : V) = 1+1 by norm_num] using hk
      simp [u0]
    rcases h with rfl|rfl <;> simp [addrVal,bound_position,hd_addr,addr1]
  intro k
  rw [free,show (2 : V) = 1+1 by norm_num,← add_assoc,tl_addr,tl_addr]

theorem Truth.implies (sat : Truth N E S Dom) (hu : IsSemiformula ℒₛₑₜ n u)
    (hv : IsSemiformula ℒₛₑₜ n v) (a : u+n ≤ N) (b : imp ℒₛₑₜ u v+n ≤ N) (I : V) :
    S (imp ℒₛₑₜ u v) n I ↔ (S u n I → S v n I) := by
  unfold imp at b ⊢
  rw [sat.disj _ _ _ _ b hu.neg hv,sat.dual hu a (subBudget b (by simp)),imp_iff_not_or]

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
