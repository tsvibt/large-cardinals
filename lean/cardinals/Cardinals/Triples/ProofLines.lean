module

public import Cardinals.Triples.ConcreteReflection
public import Cardinals.Triples.ZFCInstances

/-!
# From a bounded evaluation to a trial for an actual proof code

The ten cases are the constructors of Foundation's internal one-sided sequent
calculus. At line j we test a conditional: if j codes a derivation, its end
sequent is true under every allowed assignment. Every immediate subderivation
has smaller code. This avoids flattening nonstandard trees or assuming that
their external subterm order is well-founded.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.Reflection
open Descent
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem lt_wrap (x y : M) : x < wrap x y := by
  have h : x < qqAnd x y := lt_succ_iff_le.mpr
    ((le_pair_left x y).trans (le_pair_right 4 _))
  exact h.trans (lt_succ_iff_le.mpr (le_pair_right 7 _))

theorem numCode_ge (n : M) : n ≤ numCode n := by
  have df : ℒₒᵣ-function₁[M] numCode :=
    FFL.FirstOrder.Defined.to_definable ⟨numCode_defined.df⟩
  refine Descent.induction (P := fun i => i ≤ numCode i) ?_ (by simp) ?_ n
  · definability
  intro i ih
  rw [numCode_succ]
  exact succ_le_iff_lt.mpr (ih.trans_lt (lt_wrap _ _))

/-- The block count is already bounded by the axiom code. -/
theorem index_lt (φ : SetTheorySemisentence 1) (n : M) : n < application φ n :=
  (numCode_ge n).trans_lt (lt_wrap _ _)

theorem numCode_closed (n : M) : (ℒₛₑₜ).IsSemisentence 1 (numCode n) := by
  have df : ℒₒᵣ-function₁[M] numCode :=
    FFL.FirstOrder.Defined.to_definable ⟨numCode_defined.df⟩
  have dc : ℒₒᵣ-relation[M] (ℒₛₑₜ).IsSemisentence :=
    FFL.FirstOrder.Defined.to_definable ⟨(Language.IsSemisentence.defined (L := ℒₛₑₜ) (V := M)).defined.2⟩
  refine Descent.induction (P := fun n => (ℒₛₑₜ).IsSemisentence 1 (numCode n)) ?_ ?_ ?_ n
  · apply Language.DefinableRel.comp (P := (ℒₛₑₜ).IsSemisentence) <;> infer_instance
  · rw [← Nat.cast_zero (R := M), numCode_quote]
    simpa using Language.IsSemisentence.quote (V := M) (Iteration.number 0)
  intro i hi
  rw [numCode_succ, wrap, Language.IsSemisentence.exs_iff, Language.IsSemisentence.and_iff]
  refine ⟨⟨⟨hi.isSemiformula.isUFormula, hi.isSemiformula.bv_le.trans le_self_add⟩,
    hi.freeVariables_eq⟩, ?_⟩
  simpa [← one_add_one_eq_two] using Language.IsSemisentence.quote (V := M) increment

theorem application_closed (φ : SetTheorySemisentence 1) (n : M) :
    (ℒₛₑₜ).IsSentence (application φ n) := by
  rw [Language.IsSentence, application, wrap, Language.IsSemisentence.exs_iff,
    Language.IsSemisentence.and_iff, zero_add]
  exact ⟨numCode_closed n, by simpa using Language.IsSemisentence.quote (V := M) φ⟩

/-- One local evaluation for a proof of code D. Only codes below D need
compositional rules. Assignments are arbitrary arithmetically coded data.
A false universal must yield a fresh assignment falsifying its open instance.
The old formulas are read there after a shift of their free variables. -/
structure Evaluation (D : M) where
  ok : M → Prop
  sat : M → M → Prop
  okDef : ℒₒᵣ-predicate ok
  satDef : ℒₒᵣ-relation sat
  top : ∀ e, ok e → qqVerum < D → sat e qqVerum
  complement : ∀ e, ok e → ∀ p < D, IsFormula ℒₛₑₜ p → neg ℒₛₑₜ p < D →
    (sat e (neg ℒₛₑₜ p) ↔ ¬sat e p)
  conj : ∀ e, ok e → ∀ p q, qqAnd p q < D → IsFormula ℒₛₑₜ (qqAnd p q) →
    sat e p → sat e q → sat e (qqAnd p q)
  disj : ∀ e, ok e → ∀ p q, qqOr p q < D → IsFormula ℒₛₑₜ (qqOr p q) →
    sat e p ∨ sat e q → sat e (qqOr p q)
  drop : ∀ e, ok e → ∃ f, ok f ∧ ∀ p < D, IsFormula ℒₛₑₜ p → shift ℒₛₑₜ p < D →
    sat f p → sat e (shift ℒₛₑₜ p)
  fresh : ∀ e, ok e → ∀ p, qqAll p < D → IsFormula ℒₛₑₜ (qqAll p) →
    free ℒₛₑₜ p < D → ¬sat e (qqAll p) →
      ∃ f, ok f ∧ ¬sat f (free ℒₛₑₜ p) ∧
        ∀ q < D, IsFormula ℒₛₑₜ q → shift ℒₛₑₜ q < D → sat f (shift ℒₛₑₜ q) → sat e q
  witness : ∀ e, ok e → ∀ p t, qqExs p < D → IsFormula ℒₛₑₜ (qqExs p) →
    t < D → IsTerm ℒₛₑₜ t → substs1 ℒₛₑₜ t p < D →
    sat e (substs1 ℒₛₑₜ t p) → sat e (qqExs p)

namespace Evaluation
variable {D : M} (E : Evaluation D)

def valid (s : M) := ∀ e, E.ok e → ∃ p ∈ s, E.sat e p

section
variable (T : SetTheory) [T.Presentation 𝚺 1]

def lineIn (j : M) := Derivation T j → E.valid (fstIdx j)

local instance : ℒₒᵣ-relation[M] (· ∈ ·) :=
  FFL.FirstOrder.Defined.to_definable ⟨bit_defined.df⟩

open Language in
theorem lineIn_definable : ℒₒᵣ-predicate (E.lineIn T) := by
  have := E.okDef
  have := E.satDef
  have df : ℒₒᵣ-function₁[M] fstIdx :=
    FFL.FirstOrder.Defined.to_definable ⟨fstIdx_defined.df⟩
  have dd : ℒₒᵣ-predicate[M] (Derivation T) :=
    FFL.FirstOrder.Defined.to_definable ⟨(Derivation.defined (T := T)).defined.2⟩
  unfold lineIn valid
  apply Definable.imp dd
  apply Definable.all
  apply Definable.imp
  · apply DefinablePred.comp (P := E.ok)
    infer_instance
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    · apply DefinableFunction₁.comp (F := fstIdx)
      infer_instance
  · apply DefinableRel.comp (P := E.sat) <;> infer_instance

theorem seq_lt_in {j : M} (h : Derivation T j) : fstIdx j < j := by
  rcases h.case.2 with (⟨_,_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,_,_,_,_,rfl,_⟩ |
    ⟨_,_,_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩ | ⟨_,_,_,_,rfl,_⟩ | ⟨_,_,rfl,_⟩ |
    ⟨_,_,rfl,_⟩ | ⟨_,_,_,_,rfl,_⟩ | ⟨_,_,_,rfl,_⟩) <;> simp

theorem member_lt_in {j s p : M} (h : DerivationOf T j s)
    (hj : j ≤ D) (hp : p ∈ s) : p < D :=
  (lt_of_mem hp).trans ((h.1 ▸ seq_lt_in T h.2 : s < j).trans_le hj)

private theorem pick {s p e : M} (h : E.valid (insert p s)) (ok : E.ok e)
    (bad : ¬∃ q ∈ s, E.sat e q) : E.sat e p := by
  obtain ⟨q,hq,truth⟩ := h e ok
  rcases mem_bitInsert_iff.mp hq with rfl | hq
  · exact truth
  · exact (bad ⟨q,hq,truth⟩).elim

/-- Logical soundness is reduced to the initial sequents. No compositional
test is imposed on arbitrary labels of F. These hypotheses belong to the proof. -/
theorem logicalIn {j : M} (hj : j ≤ D) (past : ∀ i < j, E.lineIn T i)
    (root : ∀ s p w, j = axm s p w → p ∈ s → (ℒₛₑₜ).IsSentence p →
      T.IsAxiomWitness w p → E.valid s) : E.lineIn T j := by
  intro h
  have hs := h.isFormulaSet
  have small := (seq_lt_in T h).trans_le hj
  have before {i s : M} (hi : i < j) (d : DerivationOf T i s) : E.valid s := by
    rw [← d.1]
    exact past i hi d.2
  intro e he
  by_contra bad
  have no (p : M) (hp : p ∈ fstIdx j) : ¬E.sat e p := fun a => bad ⟨p,hp,a⟩
  have size (p : M) (hp : p ∈ fstIdx j) := (lt_of_mem hp).trans small
  rcases h.case.2 with (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,ht⟩ | ⟨s,p,q,u,v,rfl,hpq,du,dv⟩ |
    ⟨s,p,q,u,rfl,hpq,du⟩ | ⟨s,p,u,rfl,hp,du⟩ | ⟨s,p,t,u,rfl,hp,ht,du⟩ | ⟨s,u,rfl,sub,du⟩ |
    ⟨s,u,rfl,eq,du⟩ | ⟨s,p,u,v,rfl,du,dv⟩ | ⟨s,p,w,rfl,hp,hc,hw⟩)
  all_goals simp only [fstIdx_axL, fstIdx_verumIntro, fstIdx_andIntro, fstIdx_orIntro,
    fstIdx_allIntro, fstIdx_exsIntro, fstIdx_wkRule, fstIdx_shiftRule, fstIdx_cutRule,
    fstIdx_axm] at no size bad hs
  · exact no _ hn ((E.complement e he p (size _ hp) (hs p hp) (size _ hn)).mpr (no _ hp))
  · exact no _ ht (E.top e he (size _ ht))
  · exact no _ hpq (E.conj e he p q (size _ hpq) (hs _ hpq)
      (E.pick (before (by simp) du) he bad) (E.pick (before (by simp) dv) he bad))
  · obtain ⟨r,hr,a⟩ := before (by simp) du e he
    exact no _ hpq (E.disj e he p q (size _ hpq) (hs _ hpq) (by
      rcases mem_bitInsert_iff.mp hr with rfl | hr
      · exact Or.inl a
      rcases mem_bitInsert_iff.mp hr with rfl | hr
      · exact Or.inr a
      · exact (no _ hr a).elim))
  · have hu := (s_lt_allIntro s p u).le.trans hj
    obtain ⟨f,hf,nf,lift⟩ := E.fresh e he p (size _ hp) (hs _ hp)
      (member_lt_in T du hu (mem_insert _ _)) (no _ hp)
    obtain ⟨r,hr,a⟩ := before (by simp) du f hf
    have sr := member_lt_in T du hu hr
    rcases mem_bitInsert_iff.mp hr with rfl | hr
    · exact nf a
    obtain ⟨q,hq,rfl⟩ := mem_setShift_iff.mp hr
    exact no _ hq (lift q (size _ hq) (hs _ hq) sr a)
  · exact no _ hp (E.witness e he p t (size _ hp) (hs _ hp) ((t_lt_exsIntro _ _ _ _).trans_le hj)
      ht (member_lt_in T du ((d_lt_exsIntro _ _ _ _).le.trans hj) (mem_insert _ _))
      (E.pick (before (by simp) du) he bad))
  · obtain ⟨p,hp,a⟩ := past u (by simp) du e he
    exact no p (sub hp) a
  · obtain ⟨f,hf,down⟩ := E.drop e he
    obtain ⟨p,hp,a⟩ := past u (by simp) du f hf
    have mem : shift ℒₛₑₜ p ∈ s := eq.symm ▸ shift_mem_setShift hp
    exact no _ mem (down p (member_lt_in T ⟨rfl,du⟩ ((d_lt_shiftRule _ _).le.trans hj) hp)
      (du.isFormulaSet _ hp) (size _ mem) a)
  · have pp := E.pick (before (by simp) du) he bad
    have np := E.pick (before (by simp) dv) he bad
    exact (E.complement e he p
      (member_lt_in T du ((d₁_lt_cutRule _ _ _ _).le.trans hj) (mem_insert _ _))
      (du.isFormulaSet p (mem_insert _ _))
      (member_lt_in T dv ((d₂_lt_cutRule _ _ _ _).le.trans hj) (mem_insert _ _))).mp np pp
  · exact bad (root s p w rfl hp hc hw e he)

end

/- The original descent compares against the theory with blocks. -/

def line (j : M) := E.lineIn Iteration.theory j

theorem line_definable : ℒₒᵣ-predicate E.line := E.lineIn_definable Iteration.theory

theorem seq_lt {j : M} (h : Derivation Iteration.theory j) : fstIdx j < j :=
  seq_lt_in Iteration.theory h

theorem member_lt {j s p : M} (h : DerivationOf Iteration.theory j s)
    (hj : j ≤ D) (hp : p ∈ s) : p < D :=
  member_lt_in Iteration.theory h hj hp

theorem logical {j : M} (hj : j ≤ D) (past : ∀ i < j, E.line i)
    (root : ∀ s p w, j = axm s p w → p ∈ s → (ℒₛₑₜ).IsSentence p →
      Iteration.theory.IsAxiomWitness w p → E.valid s) : E.line j :=
  E.logicalIn Iteration.theory hj past root

end Evaluation
end Cardinals.Triples.Reflection
end
