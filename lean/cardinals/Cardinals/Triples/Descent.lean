module

public import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# The height and edge budget for full-domain triples

This is the nested induction of §§4–5 of *Full-domain triples and iterated ineffability*.
The trial stays fixed. All lengths, heights and residuals are elements of the surrounding
model of PA. In particular a newly assigned length may be nonstandard.

The local transition hypotheses below are obligations of the column and command calculus.
The induction uses definability of the active configurations, including all their data
packed existentially. It never inducts on an arbitrary subset of a nonstandard model.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Descent

variable {M : Type*} [ORingStructure M] [hPA : M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Induction over an arbitrary definable predicate with parameters in the PA model. -/
theorem induction {P : M → Prop} (d : ℒₒᵣ-predicate P)
    (zero : P 0) (step : ∀ n, P n → P (n + 1)) : ∀ n, P n := by
  have : M↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ => True) :=
    models_of_ss hPA Set.subset_union_right
  obtain ⟨φ,hφ⟩ := d.definable
  let : Inhabited M := ⟨0⟩
  refine InductionScheme.succ_induction (C := fun _ => True)
    ⟨φ.enumerateFVar, (Rew.rewriteMap φ.idxOfFVar) ▹ φ, trivial, ?_⟩ zero step
  intro x
  simp [Semiformula.eval_rewriteMap, hφ.iff]

/-- A successor uses three witness rules, two pairings and two groups of comparisons.
At zero residual reserve enough for a terminal club argument or a limit move. -/
def required (a n : M) := (2 * a + 5) * n + (a + 2)

/-- The support numeral requested by the limit command. -/
def support (a m : M) := (2 * a + 10) * (m + 2)

theorem support_covers (a m : M) : required a m + 1 < support a m := by
  unfold support required
  rw [mul_add]
  have c : (5 : M) ≤ 10 := by
    simpa using (Nat.cast_le (α := M)).mpr (show 5 ≤ 10 by decide)
  have first : (2 * a + 5) * m ≤ (2 * a + 10) * m :=
    mul_le_mul_of_nonneg_right (add_le_add_right c _) (by simp)
  rw [add_assoc]
  apply add_lt_add_of_le_of_lt first
  have ha : a ≤ 2 * a := by rw [two_mul]; simp
  have h : a + 2 + 1 < 2 * a + 10 := by
    rw [add_assoc]
    refine add_lt_add_of_le_of_lt ha ?_
    norm_num
    simpa using (Nat.cast_lt (α := M)).mpr (show 3 < 10 by decide)
  exact lt_of_lt_of_le h (by rw [mul_two]; simp)

/-- Local obligations for a fixed trial, including its distinguished pair and commands.
`active b n h l` means that some active state has residual ω·b+n, height h and l future
edges. `held b m h p` includes presence of the actual support numeral p at the new start,
with its retained data. Predicates can depend on the trial as a parameter.

A successor and a limit transition can change all labels and the upper cutoff. A restart
discards the old future. No upper bound on the new length m appears in these rules. -/
structure Rules (a base : M) where
  active : M → M → M → M → Prop
  defined : ℒₒᵣ-relation₄ active
  held : M → M → M → M → Prop
  succ : ∀ b n h l, base ≤ h → 2 * a + 5 ≤ l → active b (n + 1) h l →
    ∃ l', l ≤ l' + (2 * a + 5) ∧ active b n h l'
  limit : ∀ b h l, base ≤ h → 1 ≤ l → active (b + 1) 0 h l →
    ∃ m, 0 < m ∧ held b m h (support a m)
  restart : ∀ b m h p, base ≤ h → held b m (h + 1) p → active b m h p
  terminal : ∀ h l, base ≤ h → a + 2 ≤ l → ¬ active 0 0 h l

namespace Rules
variable {a base : M} (R : Rules a base)

/-- At any positive block residual one edge suffices to change height. -/
theorem drop {b h l : M} (hh : base + (b + 1) ≤ h) (hl : 1 ≤ l)
    (st : R.active (b + 1) 0 h l) :
    ∃ m h', 0 < m ∧ h = h' + 1 ∧ base + b ≤ h' ∧ R.active b m h' (support a m) := by
  obtain ⟨m, hm, held⟩ := R.limit b h l (le_self_add.trans hh) hl st
  obtain ⟨k,hk⟩ := le_iff_exists_add.mp hh
  have e : h = base + b + k + 1 := by rw [hk, ← add_assoc, add_right_comm]
  rw [e] at held
  exact ⟨m, base + b + k, hm, e, le_self_add, R.restart _ _ _ _ (by simp) held⟩

/-- The inner induction takes as input only the zero-residual obstruction. -/
theorem finishBlock (b : M)
    (stop : ∀ h l, base + b ≤ h → required a 0 ≤ l → ¬ R.active b 0 h l) :
    ∀ n h l, base + b ≤ h → required a n ≤ l → ¬ R.active b n h l := by
  refine induction ?_ stop ?_
  · have d := R.defined
    unfold required
    definability
  intro n ih h l hh hl st
  have cost : required a (n + 1) = required a n + (2 * a + 5) := by
    unfold required
    rw [mul_add, mul_one, add_right_comm]
  rw [cost] at hl
  obtain ⟨l', left, st'⟩ := R.succ b n h l (le_self_add.trans hh) (le_add_self.trans hl) st
  exact ih h l' hh (le_of_add_le_add_right (hl.trans left)) st'

/-- The nested induction holds for arbitrary block counts in the surrounding PA model.
The height reserve only pays for the number of blocks. -/
theorem impossible : ∀ b n h l, base + b ≤ h → required a n ≤ l → ¬ R.active b n h l := by
  refine induction ?_ ?_ ?_
  · have d := R.defined
    unfold required
    definability
  · apply R.finishBlock
    simpa [required] using R.terminal
  intro b ih
  apply R.finishBlock
  intro h l hh hl st
  have one : 1 ≤ required a 0 := by
    simp only [required, mul_zero, zero_add]
    exact (show (1 : M) ≤ 2 by rw [← one_add_one_eq_two]; simp).trans le_add_self
  obtain ⟨m, h', _, _, hh', st'⟩ := R.drop hh (one.trans hl) st
  exact ih m h' _ hh' (le_self_add.trans (support_covers a m).le) st'

/-- The first limit may have fewer than a+2 edges available after initialization. -/
theorem impossible_at_limit {r h l : M} (hr : 0 < r) (hh : base + r ≤ h) (hl : 1 ≤ l) :
    ¬ R.active r 0 h l := by
  intro st
  obtain ⟨b, rfl⟩ := eq_succ_of_pos hr
  obtain ⟨m, h', _, _, hh', st'⟩ := R.drop hh hl st
  exact R.impossible b m h' _ hh' (le_self_add.trans (support_covers a m).le) st'

/-- A bound B fixed before initialization covers any positive r assigned later below B.
Only the start rule spends a+2 edges from the original a+4. -/
theorem noStart {B h l : M} (hh : base + B ≤ h) (hl : a + 4 ≤ l) :
    ¬ ∃ r l', 0 < r ∧ r ≤ B ∧ l ≤ l' + (a + 2) ∧ R.active r 0 h l' := by
  rintro ⟨r,l',hr,hB,cost,st⟩
  have reserve : 1 + (a + 2) ≤ a + 4 := by
    rw [add_left_comm]
    exact add_le_add_right (by norm_num; simpa using
      (Nat.cast_le (α := M)).mpr (show 3 ≤ 4 by decide)) _
  exact R.impossible_at_limit hr ((add_le_add_right hB base).trans hh)
    (le_of_add_le_add_right (reserve.trans (hl.trans cost))) st

end Rules

/-- A single arithmetic sentence for a supplied pair of configuration formulas.
All free parameters are universally closed outside both inductions. -/
def descentSentence (A H : ArithmeticSemiformula ℕ 4) : ArithmeticSentence :=
  (“∀ a t,
      (∀ b n h l, t ≤ h → 2 * a + 5 ≤ l → !A b (n + 1) h l →
        ∃ e, l ≤ e + (2 * a + 5) ∧ !A b n h e) →
      (∀ b h l, t ≤ h → 1 ≤ l → !A (b + 1) 0 h l →
        ∃ m, 0 < m ∧ !H b m h ((2 * a + 10) * (m + 2))) →
      (∀ b m h p, t ≤ h → !H b m (h + 1) p → !A b m h p) →
      (∀ h l, t ≤ h → a + 2 ≤ l → ¬!A 0 0 h l) →
      ∀ B h l, t + B ≤ h → a + 4 ≤ l →
        ¬∃ r e, 0 < r ∧ r ≤ B ∧ l ≤ e + (a + 2) ∧ !A r 0 h e” : Formula ℒₒᵣ ℕ).univCl

theorem inPA (A H : ArithmeticSemiformula ℕ 4) :
    𝗣𝗔 ⊢ descentSentence A H := by
  apply Arithmetic.complete.{0}
  intro V _ _
  simp [descentSentence]
  intro e a base s l r t B h len hh hl
  let active (b n h l : V) := A.Eval ![b,n,h,l] e
  let held (b n h l : V) := H.Eval ![b,n,h,l] e
  have d : ℒₒᵣ-relation₄ active := by
    refine ⟨⟨(Rew.rewriteMap e) ▹ A, ?_⟩⟩
    intro v
    simp [active, Semiformula.eval_rewriteMap, ← Matrix.fun_eq_vec_four]
  let R : Rules a base := ⟨active,d,held,s,l,r,t⟩
  intro b left
  by_contra! bad
  exact R.noStart hh hl ⟨b, left, pos_of_ne_zero bad.1, bad.2.1, bad.2.2⟩

end Cardinals.Triples.Descent
