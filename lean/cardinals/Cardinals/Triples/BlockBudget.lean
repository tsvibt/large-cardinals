module

public import Cardinals.Triples.BottomSupport

/-!
# Numerical witnesses for a fresh block

Sections 4–5 of the iterated ineffability draft. In the arithmetic
model the parameter a, the numeral K = 2a+10 and the chosen length m
can all be nonstandard. Use an actual array of successor calculations
to identify K, and literal addition and multiplication graphs for the
budget. The graph exists at exactly the times when its output is present.
-/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.Block
open IsMapping Language Descent

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H B a k m p D i : V} {t : Valid q g e s} {y : Labels s}

/-- Each term, including the final output, has to be present at time v. -/
def Numeral (t : Valid q g e s) (H B v k D : V) : Prop :=
  zget D 0 = 0 ∧ (∀ i < k, zget D (i+1) = zget D i + 1) ∧
    ∀ i ≤ k, Present t H B v (zget D i)

theorem Numeral.value {v : V} (d : Numeral t H B v k D) : ∀ i ≤ k, zget D i = i := by
  refine Descent.induction ?_ (fun _ => d.1) ?_
  · apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    · infer_instance
  intro j ih hj
  have lt := lt_iff_succ_le.mpr hj
  rw [d.2.1 j lt, ih lt.le]

theorem Numeral.present {v : V} (d : Numeral t H B v k D) : Present t H B v k := by
  have last := d.2.2 k le_rfl
  rwa [d.value k le_rfl] at last

theorem numeral_exists (p : Present t H B y k) : ∃ D, Numeral t H B y k D := by
  obtain ⟨D,vals⟩ := array_choice (n := k+1) (R := fun i x => x = i)
    (by apply DefinableRel.comp (P := Eq) <;> infer_instance) (fun i _ => ⟨i,rfl⟩)
  have eq (i) (hi : i ≤ k) := vals i (le_iff_lt_succ.mp hi)
  refine ⟨D,eq 0 zero_le,?_,?_⟩
  · intro i hi
    rw [eq _ (lt_iff_succ_le.mp hi),eq _ hi.le]
  intro i hi
  rw [eq i hi]
  exact p.down hi

/-- The same numeral array supplies 2 and K. The two remaining arithmetic
graphs include the intermediate value u = m+2. -/
def Budget (t : Valid q g e s) (H B a v m p : V) : Prop :=
  ∃ D u, Numeral t H B v (2*a+10) D ∧ Present t H B v m ∧
    Present t H B v u ∧ u = m + zget D 2 ∧
    Present t H B v p ∧ p = zget D (2*a+10) * u

theorem two_le (a : V) : 2 ≤ 2*a+10 := by
  have lt : (2:V) ≤ 10 := by
    simpa using (Nat.cast_le (α := V)).mpr (show 2 ≤ 10 by decide)
  exact lt.trans le_add_self

theorem covers_inputs (a m : V) :
    2*a+10 ≤ support a m ∧ m+2 ≤ support a m := by
  have h : (1:V) ≤ 2 := by rw [← one_add_one_eq_two]; simp
  have l := mul_le_mul_of_nonneg_left (h.trans (le_add_self : (2:V) ≤ m+2))
    (show (0:V) ≤ 2*a+10 from zero_le)
  have r := mul_le_mul_of_nonneg_right (h.trans (two_le a))
    (show (0:V) ≤ m+2 from zero_le)
  rw [mul_one] at l
  rw [one_mul] at r
  exact ⟨l,r⟩

theorem Budget.read {v : V} (d : Budget t H B a v m p) :
    p = support a m ∧ Present t H B v p ∧ Present t H B v m := by
  obtain ⟨D,u,numcalc,pm,_,hu,pp,hp⟩ := d
  rw [numcalc.value _ (two_le a)] at hu
  rw [numcalc.value _ le_rfl,hu] at hp
  exact ⟨hp,pp,pm⟩

theorem budget_iff (t : Valid q g e s) (H B a : V) (y : Labels s) (m p : V) :
    Budget t H B a y m p ↔ p = support a m ∧ Present t H B y p := by
  constructor
  · exact fun d => ⟨d.read.1,d.read.2.1⟩
  rintro ⟨rfl,available⟩
  obtain ⟨hk,hu⟩ := covers_inputs a m
  obtain ⟨D,numcalc⟩ := numeral_exists (available.down hk)
  exact ⟨D,m+2,numcalc,available.down (le_self_add.trans hu),available.down hu,
    by rw [numcalc.value _ (two_le a)],available,by rw [numcalc.value _ le_rfl]; rfl⟩

/-- The witness gives both enough edges for all successor steps and a
strict bound on the numerical request in this particular finite table. -/
theorem Budget.room {v : V} (d : Budget t H B a v m p) : required a m + 1 < p ∧ p < s :=
  ⟨d.read.1.symm ▸ support_covers a m,d.read.2.1.bound⟩

end Cardinals.Triples.Code.Internal.Block
end
