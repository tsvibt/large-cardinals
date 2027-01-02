module

public import Cardinals.Triples.StageUnionReduction

/-! Arity and absence of free variables for the actual recursive codes. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.StageUnion
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Profile.Matrix
set_option maxHeartbeats 4000000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {p q N : V} {j : ℕ}

def Form (j : ℕ) (p : V) := (ℒₛₑₜ).IsSemisentence (j : V) p

theorem Form.fixed (φ : SetTheorySemisentence j) : Form j (⌜φ⌝ : V) :=
  Language.IsSemisentence.quote φ

theorem Form.and (h : Form j p) (g : Form j q) : Form j (qqAnd p q) :=
  Language.IsSemisentence.and_iff.mpr ⟨h,g⟩

theorem Form.implication (φ : SetTheorySemisentence j) (g : Form j q) :
    Form j (imp ℒₛₑₜ ⌜φ⌝ q) :=
  Language.IsSemisentence.or_iff.mpr ⟨Language.IsSemisentence.neg_iff.mpr (fixed φ),g⟩

theorem Form.all (j : ℕ) (h : Form (j+1) p) : Form j (qqAll p) :=
  Language.IsSemisentence.all_iff.mpr (by simpa only [Form,Nat.cast_succ] using h)

theorem Form.exs (j : ℕ) (h : Form (j+1) p) : Form j (qqExs p) :=
  Language.IsSemisentence.exs_iff.mpr (by simpa only [Form,Nat.cast_succ] using h)

theorem identity_subst (h : Form 2 p) : subst ℒₛₑₜ ?[qqBvar 0,qqBvar 1] p = p := by
  have hp : (ℒₛₑₜ).IsSemisentence 2 p := by simpa [Form] using h
  apply subst_eq_self hp.isSemiformula (terms_at zero_lt_two Code.Internal.MatrixPA.Syntax.lt1)
  intro i hi
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hi) with rfl | rfl <;> simp

theorem Form.up (h : Form 2 p) : Form 7 p := by
  have hp : (ℒₛₑₜ).IsSemisentence 2 p := by simpa [Form] using h
  have one : (1 : V) < ((7 : ℕ) : V) := by norm_num
  have v := terms_at (_root_.zero_lt_one.trans one) one
  have sf := hp.isSemiformula.subst v
  rw [identity_subst h] at sf
  exact ⟨sf,hp.freeVariables_eq⟩

theorem Form.step (h : Form 2 p) : Form 2 (stepCode p) :=
  exs 2 ((fixed rootPair).and (all 3 (all 4 (implication memberPair
    ((all 5 (all 6 (implication inputs h.up))).and (fixed hits))))))

theorem test_form : ∀ i : V, Form 2 (testCode i) := by
  have dt : ℒₒᵣ-function₁[V] testCode := FFL.FirstOrder.Defined.to_definable ⟨test_defined.df⟩
  have ds : ℒₒᵣ-relation[V] (ℒₛₑₜ).IsSemisentence :=
    FFL.FirstOrder.Defined.to_definable ⟨(Language.IsSemisentence.defined (L := ℒₛₑₜ) (V := V)).defined.2⟩
  apply Descent.induction (P := fun i => Form 2 (testCode i)) (by unfold Form; definability)
  · rw [show testCode (0 : V) = ⌜Construct.strongThroughDef⌝ from recursion.result_zero _]
    exact Form.fixed _
  intro i ih
  rw [test_succ]
  exact ih.step

theorem diagonal_vec : (diagonalVec : V) = ?[qqBvar 0,qqBvar 0] := by
  rw [diagonalVec,Reflection.vecCode,← Semiterm.quote_eq_encode']
  change (?[qqBvar ((0 : ℕ) : V),qqBvar ((0 : ℕ) : V)] : V) = _
  simp

theorem success_vec : (successVec : V) = ?[qqBvar 0] := by
  rw [successVec,Reflection.vecCode,← Semiterm.quote_eq_encode']
  change (?[qqBvar ((0 : ℕ) : V)] : V) = _
  simp

theorem Form.diagonal (h : Form 2 p) (j : ℕ) :
    Form (j+1) (subst ℒₛₑₜ ↑diagonalVec p) := by
  have hp : (ℒₛₑₜ).IsSemisentence 2 p := by simpa [Form] using h
  rw [diagonal_vec]
  have lt : (0 : V) < ((j+1 : ℕ) : V) := by simp
  have v := terms_at lt lt
  apply Language.IsSemisentence.of_shift_eq (hp.isSemiformula.subst v)
  rw [shift_substs hp.isSemiformula v,hp.shift_eq]
  simp

theorem Form.success (h : Form 2 p) : Form 1 (successCode p) :=
  (h.diagonal 0).and ((all 1 (implication bound (exs 2 ((fixed inSet).and
    ((fixed larger).and (h.diagonal 2)))))).and
    (all 1 (implication club (all 2 (implication boundClub (exs 3 ((fixed inClub).and
      ((fixed largerClub).and (h.diagonal 3)))))))))

theorem success_placed (h : Form 1 p) : subst ℒₛₑₜ ↑successVec p = p := by
  rw [success_vec]
  have hp : (ℒₛₑₜ).IsSemisentence 1 p := by simpa [Form] using h
  exact subst_eq_self hp.isSemiformula (by simp) (by simp)

theorem Form.place (h : Form 1 p) : Form 2 (subst ℒₛₑₜ ↑successVec p) := by
  have hp : (ℒₛₑₜ).IsSemisentence 1 p := by simpa [Form] using h
  have v : IsSemitermVec ℒₛₑₜ 1 ((2 : ℕ) : V) (successVec : V) := by simp [success_vec]
  exact ⟨hp.isSemiformula.subst v,by rw [success_placed h,hp.freeVariables_eq]⟩

theorem code_sentence (i : V) : (ℒₛₑₜ).IsSentence (code i) := by
  have h : Form 0 (code i) := Form.all 0 (Form.implication ord (Form.exs 1
    ((Form.fixed above).and (test_form i).success.place)))
  rwa [Form,Nat.cast_zero] at h

end Cardinals.Triples.StageUnion
end
