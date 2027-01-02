module

public import Cardinals.Triples.UniformOmegaFormation

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega
namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : SetTheory} [T.Presentation 𝚺 1]

open Entailment
local notation "U" => Theory.internalize V T
local notation "Frm" => Bootstrapping.Semiformula V ℒₛₑₜ
local notation "bv'" => Bootstrapping.Semiterm.bvar
local notation "fv'" => Bootstrapping.Semiterm.fvar

open scoped Cardinals.Triples.Internal
open Bootstrapping.Arithmetic

theorem checks_null (base : 𝗭 ⊆ T) (f : (ℒₒᵣ).Func 0) :
    Checks T (qqFunc 0 ⌜f⌝ (0 : V)) validTerm ∧
    Checks T (termBShift ℒₒᵣ (qqFunc 0 ⌜f⌝ (0 : V))) shifted := by
  let t : ClosedSemiterm ℒₒᵣ 0 := .func f ![]
  have e : (⌜t⌝ : V) = qqFunc 0 ⌜f⌝ 0 := rfl
  have hf : (ℒₒᵣ).IsFunc (0 : V) ⌜f⌝ := by simpa using codeIn_func_quote (V := V) f
  rw [termBShift_func hf (by simp), termBShiftVec_nil, ← e, Semiterm.empty_quote_eq_encode]
  constructor
  · apply constant_check base
    intro W
    rw [validTerm_iff, ← Semiterm.empty_quote_eq_encode]
    simp
  · apply constant_check base
    intro W
    rw [shifted_iff, ← Semiterm.empty_quote_eq_encode]
    refine ⟨⌜t⌝, by simp, ?_⟩
    have h : (ℒₒᵣ).IsFunc (0 : W.N) ⌜f⌝ := by simpa using codeIn_func_quote (V := W.N) f
    change qqFunc (0 : W.N) ⌜f⌝ 0 = termBShift ℒₒᵣ (qqFunc 0 ⌜f⌝ 0)
    rw [termBShift_func h (by simp), termBShiftVec_nil]

theorem checks_binary (base : 𝗭 ⊆ T) (f : (ℒₒᵣ).Func 2) {x y : V}
    (tx : IsUTerm ℒₒᵣ x) (ty : IsUTerm ℒₒᵣ y)
    (hx : Checks T x validTerm ∧ Checks T (termBShift ℒₒᵣ x) shifted)
    (hy : Checks T y validTerm ∧ Checks T (termBShift ℒₒᵣ y) shifted) :
    Checks T (qqFunc (2 : V) ⌜f⌝ ?[x,y]) validTerm ∧
    Checks T (termBShift ℒₒᵣ (qqFunc (2 : V) ⌜f⌝ ?[x,y])) shifted := by
  have hf : (ℒₒᵣ).IsFunc (2 : V) ⌜f⌝ := by simpa using codeIn_func_quote (V := V) f
  have hF (W : World) : (ℒₒᵣ).IsFunc (2 : W.N) (Encodable.encode f) := by
    simpa using! codeIn_func_quote (V := W.N) f
  constructor
  · obtain ⟨P,p,h⟩ := produces_func base x y (Encodable.encode f)
    refine check_mix base p hx.1 hy.1 ?_
    intro W a b c hp ta tb
    rw [validTerm_iff, h W a b c hp]
    simp [hF W, (validTerm_iff W a).mp ta, (validTerm_iff W b).mp tb]
  · rw [termBShift_func hf (by simp [tx,ty]), termBShiftVec_cons₂ tx ty]
    obtain ⟨P,p,h⟩ := produces_func base (termBShift ℒₒᵣ x) (termBShift ℒₒᵣ y)
      (Encodable.encode f)
    refine check_mix base p hx.2 hy.2 ?_
    intro W a b c hp ta tb
    rw [shifted_iff, h W a b c hp]
    obtain ⟨u,hu,rfl⟩ := (shifted_iff W a).mp ta
    obtain ⟨v,hv,rfl⟩ := (shifted_iff W b).mp tb
    refine ⟨qqFunc (2 : W.N) (Encodable.encode f) ?[u,v], by simp [hF W,hu,hv], ?_⟩
    rw [termBShift_func (hF W) (by simp [hu,hv]), termBShiftVec_cons₂ hu hv]

theorem checks_shifted (base : 𝗭 ⊆ T) {t : V} (ht : IsUTerm ℒₒᵣ t) :
    Checks T t validTerm ∧ Checks T (termBShift ℒₒᵣ t) shifted := by
  induction ht using IsUTerm.induction 𝚺 with
  | definable =>
    simp only [Checks, numAt, numberFormula, Bootstrapping.Semiformula.val_imp,
      Bootstrapping.Semiformula.val_substs]
    definability
  | bvar z => exact checks_var base z
  | fvar x => exact checks_free base x
  | func k f v hf hv ih =>
    rcases isFunc_iff_LOR.mp hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain rfl := IsUTermVec.empty_iff.mp hv
      exact checks_null base .zero
    · obtain rfl := IsUTermVec.empty_iff.mp hv
      exact checks_null base .one
    all_goals
      obtain ⟨x,y,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh.symm
      obtain ⟨tx,ty⟩ := IsUTermVec.mkSeq₂_iff.mp hv
      have hx := ih 0 (by simp)
      have hy := ih 1 (by simp)
      simp only [nth_adjoin_zero, nth_adjoin_one] at hx hy
    · exact checks_binary base .add tx ty hx hy
    · exact checks_binary base .mul tx ty hx hy

end Cardinals.Triples.UniformOmega
end
