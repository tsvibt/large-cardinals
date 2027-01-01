module

public import Cardinals.Standard
public import Cardinals.Laws

/-! A direct interpretation of full PA in Zermelo set theory, including the induction scheme
for formulas with parameters. There is no standardness hypothesis here. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic

namespace Cardinals.Omega
namespace Internal
open DirectTranslation.Model
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

local instance (priority := high) : Tarski.Structure ℒₒᵣ (translation.Model V) :=
  DirectTranslation.Model.struc translation V
local instance : Zero (translation.Model V) := ⟨(@Semiterm.Operator.Zero.zero ℒₒᵣ _).val ![]⟩
local instance : One (translation.Model V) := ⟨(@Semiterm.Operator.One.one ℒₒᵣ _).val ![]⟩
local instance : Add (translation.Model V) :=
  ⟨fun a b => (@Semiterm.Operator.Add.add ℒₒᵣ _).val ![a,b]⟩
local instance : Mul (translation.Model V) :=
  ⟨fun a b => (@Semiterm.Operator.Mul.mul ℒₒᵣ _).val ![a,b]⟩
local instance : LT (translation.Model V) :=
  ⟨fun a b => (@Semiformula.Operator.LT.lt ℒₒᵣ _).val ![a,b]⟩

local instance : Tarski.Structure.Zero ℒₒᵣ (translation.Model V) := ⟨rfl⟩
local instance : Tarski.Structure.One ℒₒᵣ (translation.Model V) := ⟨rfl⟩
local instance : Tarski.Structure.Add ℒₒᵣ (translation.Model V) := ⟨fun _ _ => rfl⟩
local instance : Tarski.Structure.Mul ℒₒᵣ (translation.Model V) := ⟨fun _ _ => rfl⟩
local instance : Tarski.Structure.LT ℒₒᵣ (translation.Model V) := ⟨fun _ _ => Iff.rfl⟩

theorem val_zero : (0 : translation.Model V).val = (0 : V) := by
  symm
  apply (func_iff' (π := translation) (f := .zero) (v := ![])).mpr
  rw [dom_iff]
  simp [translation, graph, Semiformula.Operator.val, zero_def]

theorem val_one : (1 : translation.Model V).val = (1 : V) := by
  symm
  apply (func_iff' (π := translation) (f := .one) (v := ![])).mpr
  rw [dom_iff]
  simp [translation, graph, Semiformula.Operator.val, one_def', succ]
  simpa only [one_def'] using (one_mem_ω (V := V))

theorem val_add (x y : translation.Model V) : (x + y).val = plus x.val y.val := by
  symm
  apply (func_iff' (π := translation) (f := .add) (v := ![x,y])).mpr
  exact ⟨(dom_iff _).mpr (plus_mem ((dom_iff _).mp x.dom) ((dom_iff _).mp y.dom)),
    by simp [translation, graph, Semiformula.Operator.val]⟩

theorem val_mul (x y : translation.Model V) : (x * y).val = times x.val y.val := by
  symm
  apply (func_iff' (π := translation) (f := .mul) (v := ![x,y])).mpr
  exact ⟨(dom_iff _).mpr (times_mem ((dom_iff _).mp x.dom) ((dom_iff _).mp y.dom)),
    by simp [translation, graph, Semiformula.Operator.val]⟩

theorem lt_iff (x y : translation.Model V) : x < y ↔ x.val ∈ y.val := Iff.rfl

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem eq_iff_val (x y : translation.Model V) : x = y ↔ x.val = y.val := val_inj_iff.symm

theorem all_iff (P : translation.Model V → Prop) :
    (∀ x, P x) ↔ ∀ x, ∀ h : x ∈ (ω : V), P ⟨x, (dom_iff _).mpr h⟩ :=
  ⟨fun h _ _ => h _, fun h x => h x.val ((dom_iff _).mp x.dom)⟩

theorem some_iff (P : translation.Model V → Prop) :
    (∃ x, P x) ↔ ∃ x, ∃ h : x ∈ (ω : V), P ⟨x, (dom_iff _).mpr h⟩ :=
  ⟨fun ⟨x, hx⟩ => ⟨x.val, (dom_iff _).mp x.dom, hx⟩,
    fun ⟨x, h, hx⟩ => ⟨⟨x, (dom_iff _).mpr h⟩, hx⟩⟩

theorem models_base : (translation.Model V)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := by
  constructor
  intro σ h
  cases h
  case equal φ h =>
    exact models_theory_iff.mp (inferInstance :
      (translation.Model V)↓[ℒₒᵣ] ⊧* (𝗘𝗤 ℒₒᵣ : ArithmeticTheory)) _ h
  all_goals simp [Semiformula.eval_bexsLTSucc, Semiformula.Operator.LE.def_of_Eq_of_LT]
  all_goals simp only [eq_iff_val, lt_iff, val_zero, val_one, val_add, val_mul, all_iff, some_iff]
  case addZero => exact fun _ ha => plus_zero_right ha
  case addAssoc => exact fun _ ha _ hb c _ => plus_assoc ha hb c
  case addComm => exact fun _ ha _ hb => plus_comm ha hb
  case addEqOfLt =>
    intro a ha b hb h
    obtain ⟨x, hx, hl, eq⟩ := difference ha hb h
    exact ⟨x, hx, hl, eq⟩
  case zeroLe => exact fun _ ha => zero_le ha
  case zeroLtOne => exact zero_mem_one
  case oneLeOfZeroLt => exact fun _ ha => no_gap zero_mem_ω ha
  case addLtAdd => exact fun _ ha _ hb _ hc => plus_strict ha hb hc
  case mulZero => exact fun _ ha => times_zero_right ha
  case mulOne => exact fun _ ha => times_one ha
  case mulAssoc => exact fun _ ha _ hb _ hc => times_assoc ha hb hc
  case mulComm => exact fun _ ha _ hb => times_comm ha hb
  case mulLtMul => exact fun _ ha _ hb _ hc => times_strict ha hb hc
  case distr => exact fun _ ha _ hb _ hc => times_plus ha hb hc
  case ltIrrefl => exact fun x _ => mem_irrefl x
  case ltTrans => exact fun _ _ _ _ _ hc => trans_mem hc
  case ltTri =>
    intro a ha b hb
    have := IsOrdinal.nat ha
    have := IsOrdinal.nat hb
    exact IsOrdinal.mem_trichotomy a b

/-- Pull a formula with parameters back to the ambient set structure and
apply separation there. This avoids induction on arbitrary external predicates. -/
theorem models_induction (φ : ArithmeticSemiformula ℕ 1) :
    (translation.Model V)↓[ℒₒᵣ] ⊧ (succInd φ).univCl := by
  suffices ∀ f : ℕ → translation.Model V,
      φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) → ∀ x, φ.Eval ![x] f by
    simpa [succInd, Matrix.constant_eq_singleton]
  intro f h0 hs x
  let g : ℕ → V := fun i => (f i).val
  let P : V → Prop := fun a => (translation.translate φ).Eval ![a] g
  have defP : ℒₛₑₜ-predicate P := by
    refine ⟨⟨(Rew.rewriteMap g) ▹ (translation.translate φ), ?_⟩⟩
    intro v
    simp [P, Semiformula.eval_rewriteMap, ← Matrix.fun_eq_vec_one]
  have iffP (a : translation.Model V) : P a.val ↔ φ.Eval ![a] f := by
    simpa [P, g, Matrix.constant_eq_singleton] using
      (eval_translate_iff (π := translation) (φ := φ) (e := ![a]) (ε := f))
  apply (iffP x).mp
  refine naturalNumber_induction P defP ?_ ?_ _ ((dom_iff _).mp x.dom)
  · rw [← val_zero]
    exact (iffP 0).mpr h0
  · intro y hy ih
    let t : translation.Model V := ⟨y, (dom_iff _).mpr hy⟩
    have step := (iffP (t + 1)).mpr (hs t ((iffP t).mp ih))
    rw [val_add, val_one, plus_one hy] at step
    exact step

theorem models_pa : (translation.Model V)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
  refine Semantics.ModelsSet.union_iff.mpr ⟨models_base, ?_⟩
  constructor
  intro σ h
  obtain ⟨φ, _, rfl⟩ := h
  exact models_induction φ

end Internal

def interpretation : 𝗭 ⊳! 𝗣𝗔 where
  trln := translation
  interpret_theory := by
    intro σ h
    apply SetTheory.complete.{0}
    intro M _ _ _
    apply DirectTranslation.Model.translate_iff.mpr
    exact models_theory_iff.mp (Internal.models_pa (V := M)) _ h

theorem transfer_z {σ : ArithmeticSentence} (d : 𝗣𝗔 ⊢ σ) : 𝗭 ⊢ translation.translate σ :=
  interpretation.sound d

theorem z_subset_zfc : 𝗭 ⊆ 𝗭𝗙𝗖 :=
  Set.Subset.trans (show 𝗭 ⊆ 𝗭𝗙 from Set.subset_union_left) Set.subset_union_left

theorem transfer {σ : ArithmeticSentence} (d : 𝗣𝗔 ⊢ σ) : 𝗭𝗙𝗖 ⊢ translation.translate σ :=
  Entailment.Axiomatized.weakening z_subset_zfc (transfer_z d)

end Cardinals.Omega
end
