module

public import Cardinals.Triples.NumericSyntax
public import Cardinals.Triples.BoundedRecords

/-!
# Numerical decisions on declared names

Install the decision requests before the bounded searches. The same
selected history then decides equality, strict order and both arithmetic
graphs. The proof uses declarations for the parameters alone. There is
no assumption that a sum or product belongs to the current numerical cut.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.Numeric.Extension
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
  (a : Extension n) (Q : Requests M) (u : M)

def yes (op i j k : M) := ⟪a.tag,1,op,i,j,k⟫
def no (op i j k : M) := ⟪a.tag,0,op,i,j,k⟫

theorem yes_def (op : M) : ℒₒᵣ-function₃ (a.yes op) := by
  unfold yes
  definability

theorem yes_sat (w op i j k : M) : a.backend.trials.sat w (a.yes op i j k) ↔
    atom op (value w i) (value w j) (value w k) := by
  change a.backend.dispatch w _ ↔ _
  rw [a.decode (by simp [yes])]
  simp [signed,tail,yes]

theorem no_sat (w op i j k : M) : a.backend.trials.sat w (a.no op i j k) ↔
    ¬atom op (value w i) (value w j) (value w k) := by
  change a.backend.dispatch w _ ↔ _
  rw [a.decode (by simp [no])]
  simp [signed,tail,no]

theorem inputs_iff (op i j k p : M) :
    p ∈ (a.full Q).need ⟪0,a.no op i j k⟫ ↔
      p = ⟪a.tags.decl,i⟫ ∨ p = ⟪a.tags.decl,j⟫ ∨ p = ⟪a.tags.decl,k⟫ := by
  simp [full,program,Tagged,requests,active,no,needs,tail]

theorem approved (op i j k : M) :
    (a.full Q).eligible ⟪0,a.no op i j k⟫ 0 := by
  exact .inr (.inl (by simp [active,no,tail]))

theorem package_iff (op i j k z p : M) :
    p ∈ (a.full Q).package ⟪0,a.no op i j k⟫ z ↔ p = a.yes op i j k := by
  simp [full,program,Tagged,requests,active,no,result,tail,yes]

def decision (op : M) {i j k : M}
    (hi : a.bot Q u i) (hj : a.bot Q u j) (hk : a.bot Q u k)
    (test : M → Prop)
    (eval : ∀ w, atom op (value w i) (value w j) (value w k) ↔ test w) :
    Decision (a.full Q) a.backend.trials u (a.yes op i j k) test where
  neg := a.no op i j k
  ready p hp := by
    rcases (a.inputs_iff Q op i j k p).mp hp with rfl | rfl | rfl
    · exact hi
    · exact hj
    exact hk
  answer := ⟨0,a.approved Q op i j k,fun p hp => .inl ((a.package_iff Q op i j k 0 p).mp hp)⟩
  contains z _ := (a.package_iff Q op i j k z _).mpr rfl
  decode := ⟨0,0,fun w _ _ => ⟨(a.yes_sat w op i j k).trans (eval w),
    (a.no_sat w op i j k).trans (not_congr (eval w))⟩⟩

def eqToken (i j : M) := a.yes ⟪0,0⟫ i j j
def ltToken (i j : M) := a.yes ⟪0,1⟫ i j j

theorem eqToken_def : ℒₒᵣ-function₂ a.eqToken := by
  have := a.yes_def ⟪0,0⟫
  unfold eqToken
  apply DefinableFunction₃.comp (F := a.yes ⟪0,0⟫) <;> infer_instance

theorem ltToken_def : ℒₒᵣ-function₂ a.ltToken := by
  have := a.yes_def ⟪0,1⟫
  unfold ltToken
  apply DefinableFunction₃.comp (F := a.yes ⟪0,1⟫) <;> infer_instance

theorem eq_sat (w i j : M) :
    a.backend.trials.sat w (a.eqToken i j) ↔ value w i = value w j :=
  (a.yes_sat w ⟪0,0⟫ i j j).trans (by simp [atom])

theorem lt_sat (w i j : M) :
    a.backend.trials.sat w (a.ltToken i j) ↔ value w i < value w j :=
  (a.yes_sat w ⟪0,1⟫ i j j).trans (by simp [atom])

def eq {i j : M} (hi : a.bot Q u i) (hj : a.bot Q u j) :
    Decision (a.full Q) a.backend.trials u (a.eqToken i j) (fun w => value w i = value w j) :=
  a.decision Q u ⟪0,0⟫ hi hj hj _ (by simp [atom])

def lt {i j : M} (hi : a.bot Q u i) (hj : a.bot Q u j) :
    Decision (a.full Q) a.backend.trials u (a.ltToken i j) (fun w => value w i < value w j) :=
  a.decision Q u ⟪0,1⟫ hi hj hj _ (by simp [atom])

def tests (mul : Bool) :
    GraphTests (a.full Q) a.backend.trials u (a.bot Q u) value
      (if mul then (· * ·) else (· + ·)) where
  token := a.yes ⟪1,if mul then 1 else 0⟫
  decide _ _ _ hi hj hk :=
    a.decision Q u ⟪1,if mul then 1 else 0⟫ hi hj hk _ (by cases mul <;> simp [atom])

theorem graph_iff (mul : Bool) (hs : a.backend.trials.Open u) {i j k : M}
    (hi : a.bot Q u i) (hj : a.bot Q u j) (hk : a.bot Q u k) :
    (a.full Q).chosen a.backend.trials u ((a.tests Q u mul).token i j k) ↔
      ((a.full Q).plan a.backend.trials).Supports u (fun w =>
        value w k = (if mul then (· * ·) else (· + ·)) (value w i) (value w j)) :=
  ((a.tests Q u mul).decide i j k hi hj hk).iff_support hs

/-- One internal guard simultaneously decides either sign on every declared
triple through b. In particular, this works for all four operation codes
even when the list of names is externally infinite. -/
theorem diagram (hs : a.backend.trials.Open u) (b : M) :
    ((a.full Q).plan a.backend.trials).Supports u (fun w =>
      ∀ op ≤ (⟪1,1⟫ : M), ∀ i ≤ b, ∀ j ≤ b, ∀ k ≤ b,
        a.bot Q u i → a.bot Q u j → a.bot Q u k →
        ((a.full Q).chosen a.backend.trials u (a.yes op i j k) ↔
          atom op (value w i) (value w j) (value w k)) ∧
        ((a.full Q).chosen a.backend.trials u (a.no op i j k) ↔
          ¬atom op (value w i) (value w j) (value w k))) := by
  let P := (a.full Q).plan a.backend.trials
  let last := a.yes ⟪1,1⟫ b b b
  obtain ⟨g,mem⟩ := finite_part (P.selected_def u) (last+1)
  refine ⟨g,fun p hp => ((mem p).mp hp).2,0,0,?_⟩
  intro w _ ok op hop i ii j jj k kk hi hj hk
  have cast (p : M) (le : p ≤ last) (sel : P.selected u p) : a.backend.trials.sat w p :=
    ok p ((mem p).mpr ⟨lt_succ_iff_le.mpr le,sel⟩)
  have le := pair_le_pair hop (pair_le_pair ii (pair_le_pair jj kk))
  have yes (h : P.selected u (a.yes op i j k)) :=
    (a.yes_sat w op i j k).mp (cast _ (pair_le_pair le_rfl (pair_le_pair le_rfl le)) h)
  have no (h : P.selected u (a.no op i j k)) :=
    (a.no_sat w op i j k).mp (cast _ (pair_le_pair le_rfl (pair_le_pair zero_le le)) h)
  have cases : P.selected u (a.no op i j k) ∨ P.selected u (a.yes op i j k) :=
    (a.decision Q u op hi hj hk
      (fun v => atom op (value v i) (value v j) (value v k)) (fun _ => Iff.rfl)).cases_of_open hs
  exact ⟨⟨yes,fun h => cases.resolve_left fun neg => no neg h⟩,
    ⟨no,fun h => cases.resolve_right fun pos => h (yes pos)⟩⟩

end Cardinals.Triples.Selection.Bounded.Store.Numeric.Extension
end
