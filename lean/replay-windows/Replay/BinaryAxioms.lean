module
public import Replay.Schemata

@[expose] public section

/-! A finite set of relational axioms for powers of two and binary digits.
On the standard numbers the equations determine both relations uniquely.
The same sentence holds on the common cut, including at nonstandard inputs. -/
set_option autoImplicit false
open Filter
namespace Replay.Logic.Two
open Replay.Product Replay.Product.Family Replay.Upper
noncomputable section

variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}

/-- The last two clauses use the numbers x, 2x, 2x+1, in that binding
order. The last clause then binds the digit index and its successor. -/
def binary : Two :=
  let graph := (allNum (exNum (power 1 0))).conj
    (allN 3 ((power 2 1).imp ((power 2 0).imp (eq 1 0))))
  let atZero := allN 2 ((isZero 1).imp ((succ 1 0).imp (power 1 0)))
  let double := allN 4 ((succ 3 2).imp ((power 3 1).imp ((plus 1 1 0).imp (power 2 0))))
  let parity := allN 4 ((plus 3 3 2).imp ((succ 2 1).imp
    ((isZero 0).imp ((bit 2 0).neg.conj (bit 1 0)))))
  let shift := allN 5 ((plus 4 4 3).imp ((succ 3 2).imp ((succ 1 0).imp
    (((bit 3 0).both (bit 4 1)).conj ((bit 2 0).both (bit 4 1))))))
  graph.conj (atZero.conj (double.conj (parity.conj shift)))

/-- The graph and recursion laws after eliminating the bound variables
for auxiliary arithmetic operations. -/
def BinaryLaws {α : Type} (z : α) (s : α → α) (a : α → α → α)
    (P B : α → α → Prop) : Prop :=
  ((∀ x, ∃ y, P x y) ∧ (∀ x y y', P x y → P x y' → y = y')) ∧
  P z (s z) ∧
  (∀ x y, P x y → P (s x) (a y y)) ∧
  (∀ x, ¬ B (a x x) z ∧ B (s (a x x)) z) ∧
  ∀ x i, (B (a x x) (s i) ↔ B x i) ∧ (B (s (a x x)) (s i) ↔ B x i)

theorem binary_standard {P B : ℕ → ℕ → Prop} (laws : BinaryLaws 0 Nat.succ Nat.add P B) :
    (∀ i r, P i r ↔ 2^i = r) ∧ ∀ r i, B r i ↔ r.testBit i = true := by
  obtain ⟨⟨_,hu⟩,hz,hd,hp,hs⟩ := laws
  have pow (i : ℕ) : P i (2^i) := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      rw [Nat.pow_succ,Nat.mul_two]
      exact hd i _ ih
  refine ⟨fun i r => ⟨hu i _ _ (pow i),fun e => e ▸ pow i⟩,?_⟩
  intro r i
  induction i generalizing r with
  | zero =>
    obtain ⟨x,hx⟩ : ∃ x : ℕ, r = x+x ∨ r = (x+x).succ := ⟨r/2,by omega⟩
    rw [← Nat.mod_two_eq_one_iff_testBit_zero]
    rcases hx with rfl | rfl
    · exact iff_of_false (hp x).1 (by omega)
    · exact iff_of_true (hp x).2 (by omega)
  | succ i ih =>
    obtain ⟨x,hx⟩ : ∃ x : ℕ, r = x+x ∨ r = (x+x).succ := ⟨r/2,by omega⟩
    rw [Nat.testBit_succ]
    rcases hx with rfl | rfl
    · rw [show (x+x)/2 = x by omega]
      exact (hs x i).1.trans (ih x)
    · rw [show (x+x).succ/2 = x by omega]
      exact (hs x i).2.trans (ih x)

/-- The laws characterize the standard interpretation in both directions. -/
theorem binary_standard_iff (P B : ℕ → ℕ → Prop) :
    BinaryLaws 0 Nat.succ Nat.add P B ↔
      (∀ i r, P i r ↔ 2^i = r) ∧ ∀ r i, B r i ↔ r.testBit i = true := by
  refine ⟨binary_standard,?_⟩
  rintro ⟨hp,hb⟩
  simp only [BinaryLaws,hp,hb]
  refine ⟨⟨fun i => ⟨_,rfl⟩,fun _ _ _ hx hy => hx.symm.trans hy⟩,rfl,?_,?_,?_⟩
  · rintro i _ rfl
    rw [Nat.pow_succ,Nat.mul_two]
    rfl
  · intro x
    change ¬ (x+x).testBit 0 = true ∧ (x+x).succ.testBit 0 = true
    simp only [← Nat.mod_two_eq_one_iff_testBit_zero]
    omega
  · intro x i
    change ((x+x).testBit i.succ = true ↔ _) ∧ ((x+x).succ.testBit i.succ = true ↔ _)
    simp only [Nat.testBit_succ, show (x+x)/2 = x by omega, show (x+x).succ/2 = x by omega]
    exact ⟨trivial,trivial⟩

variable (h : Arithmetic G) (hc : G.Cut I) (nums : List (Subtype I)) (sets : List (Domain I))

theorem binary_eval_iff :
    binary.eval h hc nums sets ↔
      BinaryLaws (beginning hc) (nextTime h.toRich hc) (addTime h hc)
        (fun x y => powTime hc x = y) (fun x i => numBit x.val i.val = true) := by
  simp only [binary, allN, allNum_eval, both_eval, imp_eval, eval,
    List.getD_cons_succ, List.getD_cons_zero]
  constructor
  · rintro ⟨hg,hz,hd,hp,hs⟩
    exact ⟨hg,hz _ _ rfl rfl,fun x y e => hd x _ y _ rfl e rfl,
      fun x => hp x _ _ _ rfl rfl rfl,fun x i => hs x _ _ i _ rfl rfl rfl⟩
  · rintro ⟨hg,hz,hd,hp,hs⟩
    refine ⟨hg,?_,?_,?_,?_⟩
    · rintro _ _ rfl rfl
      exact hz
    · rintro x _ y _ rfl he rfl
      exact hd x y he
    · rintro x _ _ _ rfl rfl rfl
      exact hp x
    · rintro x _ _ i _ rfl rfl rfl
      exact hs x i

theorem binary_eval : binary.eval h hc nums sets := by
  apply (binary_eval_iff h hc nums sets).mpr
  refine ⟨⟨fun x => ⟨_,rfl⟩,fun _ _ _ hx hy => hx.symm.trans hy⟩,?_,?_,?_,?_⟩
  · apply time_eq.mpr
    filter_upwards [G.exp_eq (beginning hc).val,nextTime_eq h.toRich hc (beginning hc),
      beginning_eq hc] with i he hs hz
    change coord (G.exp (beginning hc).val) i = _
    rw [he,hs,hz]
    rfl
  · rintro x _ rfl
    apply time_eq.mpr
    filter_upwards [G.exp_eq (nextTime h.toRich hc x).val,nextTime_eq h.toRich hc x,
      addTime_eq h hc (powTime hc x) (powTime hc x),G.exp_eq x.val] with i he hs ha hx
    change coord (powTime hc x).val i = _ at hx
    change coord (G.exp (nextTime h.toRich hc x).val) i = _
    rw [he,hs,ha,hx,Nat.pow_succ,Nat.mul_two]
  · intro x
    let y := addTime h hc x x
    let z := nextTime h.toRich hc y
    let b := beginning hc
    have hy : ∀ᶠ i in U, (coord y.val i).testBit (coord b.val i) = numBit y.val b.val := agrees _
    have hz : ∀ᶠ i in U, (coord z.val i).testBit (coord b.val i) = numBit z.val b.val := agrees _
    obtain ⟨i,h1,h2,h3,h4,h5⟩ := (hy.and (hz.and ((beginning_eq hc).and
      ((nextTime_eq h.toRich hc y).and (addTime_eq h hc x x))))).exists
    change ¬ numBit y.val b.val = true ∧ numBit z.val b.val = true
    rw [← h1,← h2,h3,h4,h5,← Nat.mod_two_eq_one_iff_testBit_zero,
      ← Nat.mod_two_eq_one_iff_testBit_zero]
    omega
  · intro x k
    let y := addTime h hc x x
    let z := nextTime h.toRich hc y
    let l := nextTime h.toRich hc k
    have hx : ∀ᶠ i in U, (coord x.val i).testBit (coord k.val i) = numBit x.val k.val := agrees _
    have hy : ∀ᶠ i in U, (coord y.val i).testBit (coord l.val i) = numBit y.val l.val := agrees _
    have hz : ∀ᶠ i in U, (coord z.val i).testBit (coord l.val i) = numBit z.val l.val := agrees _
    obtain ⟨i,h1,h2,h3,h4,h5,h6⟩ := (hx.and (hy.and (hz.and ((nextTime_eq h.toRich hc k).and
      ((nextTime_eq h.toRich hc y).and (addTime_eq h hc x x)))))).exists
    change (numBit y.val l.val = true ↔ numBit x.val k.val = true) ∧
      (numBit z.val l.val = true ↔ numBit x.val k.val = true)
    rw [← h1,← h2,← h3,h4,h5,h6,Nat.testBit_add_one,Nat.testBit_add_one,
      show (coord x.val i + coord x.val i)/2 = coord x.val i by omega,
      show (coord x.val i + coord x.val i + 1)/2 = coord x.val i by omega]
    exact ⟨Iff.rfl,Iff.rfl⟩

end
end Replay.Logic.Two
