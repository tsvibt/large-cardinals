module

public import Cardinals.Triples.AssignmentClosure

/-!
# Reading the templates wrapped around a scheme matrix

The depths used by the template are standard. The formula inserted in a
template can be an arbitrary code of the arithmetic model.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Names

structure MatrixLaw (A : Logic ℒₛₑₜ M) (j : ℕ) (p : M) (P : M → Prop) : Prop where
  form : IsSemiformula ℒₛₑₜ (j : M) p
  sat : ∀ e, A.sat e p ↔ P e

namespace Reads
variable {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}
    (a : D.Reads A R) {j : ℕ} {p q : M} {P Q : M → Prop}
include a

theorem andLaw (h : MatrixLaw A j p P) (g : MatrixLaw A j q Q) :
    MatrixLaw A j (qqAnd p q) (fun e => P e ∧ Q e) :=
  ⟨IsSemiformula.and.mpr ⟨h.form,g.form⟩, fun e =>
    (A.conj (a.ok _ e) h.form g.form).trans (and_congr (h.sat e) (g.sat e))⟩

theorem impLaw (h : MatrixLaw A j p P) (g : MatrixLaw A j q Q) :
    MatrixLaw A j (imp ℒₛₑₜ p q) (fun e => P e → Q e) := by
  refine ⟨IsSemiformula.imp.mpr ⟨h.form,g.form⟩,?_⟩
  intro e
  rw [imp,A.disj (a.ok _ e) h.form.neg g.form,A.complement (a.ok _ e) h.form,
    h.sat,g.sat,imp_iff_not_or]

theorem iffLaw (h : MatrixLaw A j p P) (g : MatrixLaw A j q Q) :
    MatrixLaw A j (Bootstrapping.iff ℒₛₑₜ p q) (fun e => P e ↔ Q e) := by
  have z := a.andLaw (a.impLaw h g) (a.impLaw g h)
  exact ⟨z.form,fun e => (z.sat e).trans ⟨fun l => ⟨l.1,l.2⟩,fun l => ⟨l.mp,l.mpr⟩⟩⟩

theorem allLaw (h : MatrixLaw A (j+1) p P) :
    MatrixLaw A j (qqAll p) (fun e => ∀ x, D.name x → P (push x e)) := by
  have form : IsSemiformula ℒₛₑₜ ((j : M)+1) p := by simpa using h.form
  refine ⟨IsSemiformula.all.mpr form,?_⟩
  intro e
  rw [A.univ (a.ok _ e) form]
  exact forall_congr' fun x => by rw [a.names,a.binder,h.sat]

theorem exLaw (h : MatrixLaw A (j+1) p P) :
    MatrixLaw A j (qqExs p) (fun e => ∃ x, D.name x ∧ P (push x e)) := by
  have form : IsSemiformula ℒₛₑₜ ((j : M)+1) p := by simpa using h.form
  refine ⟨IsSemiformula.exs.mpr form,?_⟩
  intro e
  rw [A.ex (a.ok _ e) form]
  exact exists_congr fun x => by rw [a.names,a.binder,h.sat]

/-- Read a pair of bound variables at this depth, in the specified order. -/
theorem atomicLaw (r : M) (hr : r = 0 ∨ r = 1) (i k : ℕ) (hi : i < j) (hk : k < j) :
    MatrixLaw A j (qqRel 2 r ?[qqBvar (i : M),qqBvar (k : M)])
      (fun e => R r (D.bound e i) (D.bound e k)) := by
  have rel : (ℒₛₑₜ).IsRel (2 : M) r := by
    change M ⊧/![(2 : M),r] (“a b. a = 2 ∧ (b = 0 ∨ b = 1)” : ArithmeticSemisentence 2)
    simpa using hr
  have vec : IsSemitermVec ℒₛₑₜ 2 (j : M) ?[qqBvar (i : M),qqBvar (k : M)] := by
    simp [hi,hk]
  refine ⟨by simp [rel,vec],?_⟩
  intro e
  rw [a.binary rel vec,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero,val_bvar,val_bvar]

theorem oneLaw (h : MatrixLaw A 1 p P) (i : ℕ) (hi : i < j) :
    MatrixLaw A j (subst ℒₛₑₜ ?[qqBvar (i : M)] p)
      (fun e => P ?[?[e.[0].[i]],e.[1]]) := by
  have hp : IsSemiformula ℒₛₑₜ (1 : M) p := by simpa using h.form
  have hw : IsSemitermVec ℒₛₑₜ 1 (j : M) ?[qqBvar (i : M)] := by simp [hi]
  refine ⟨hp.subst hw,?_⟩
  intro e
  refine (a.simultaneous ?_ hw hp).trans (h.sat _)
  refine ⟨?_,fun _ => by simp [param]⟩
  intro z hz
  have eq : z = 0 := by simpa using hz
  simp [eq,bound]

theorem twoLaw (h : MatrixLaw A 2 p P) (i k : ℕ) (hi : i < j) (hk : k < j) :
    MatrixLaw A j (subst ℒₛₑₜ ?[qqBvar (i : M),qqBvar (k : M)] p)
      (fun e => P ?[?[e.[0].[i],e.[0].[k]],e.[1]]) := by
  have hp : IsSemiformula ℒₛₑₜ (2 : M) p := by simpa using h.form
  have hw : IsSemitermVec ℒₛₑₜ 2 (j : M) ?[qqBvar (i : M),qqBvar (k : M)] := by
    simp [hi,hk]
  refine ⟨hp.subst hw,?_⟩
  intro e
  refine (a.simultaneous ?_ hw hp).trans (h.sat _)
  refine ⟨?_,fun _ => by simp [param]⟩
  intro z hz
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hz) with rfl | rfl <;> simp [bound]

end Reads
end Names

end Cardinals.Triples.Selection
end
