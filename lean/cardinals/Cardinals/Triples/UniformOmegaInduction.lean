module

public import Cardinals.Triples.UniformOmegaCombine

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

def compiled {t : V} (ht : IsSemiterm ℒₒᵣ 1 t) : Frm 2 :=
  ⟨term 1 t, by simpa [one_add_one_eq_two] using term_typed ht⟩

theorem compiled_shift {t : V} (ht : IsSemiterm ℒₒᵣ 1 t) (h : termShift ℒₒᵣ t = t) :
    (compiled ht).shift = compiled ht :=
  Bootstrapping.Semiformula.ext (term_closed ht h).shift_eq

def seed (t : ClosedSemiterm ℒₒᵣ 1) : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ (((dom0 ⇜ ![#0]) ⋏ ((Iteration.number (Encodable.encode t) ⇜ ![#1]) ⋏
    (dom0 ⇜ ![#2]))) 🡒 ((validTerm ⇜ ![#1]) ⋏
    ((translation.varEqual t ⇜ ![#2,#0]) 🡘 (evalGraph ⇜ ![#2,#0,#1]))))

theorem seed_proof (t : ClosedSemiterm ℒₒᵣ 1) : 𝗭 ⊢ seed t := by
  apply SetTheory.complete.{0}
  intro M _ _ _
  let W : World := ⟨M, inferInstance, inferInstance, inferInstance⟩
  suffices ∀ r y : M, y ∈ ω → r ∈ ω →
      (M ⊧/![ofNat (Encodable.encode t)] validTerm) ∧
      ((M ⊧/![r,y] (translation.varEqual t)) ↔
        (M ⊧/![r,y,ofNat (Encodable.encode t)] evalGraph)) by
    simpa [seed, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq, Matrix.comp_vecCons',
      Matrix.constant_eq_singleton] using this
  intro r y hy hr
  let Y : W.N := ⟨y, (dom_iff _).mpr hy⟩
  let R : W.N := ⟨r, (dom_iff _).mpr hr⟩
  have e : (⌜t⌝ : W.N).val = ofNat (Encodable.encode t) := by
    rw [Semiterm.empty_quote_eq_encode, numeral_value]
    rfl
  rw [← e]
  refine ⟨(validTerm_iff W ⌜t⌝).mpr (Semiterm.empty_quote_isUTerm _), ?_⟩
  rw [evalGraph_iff W R Y ⌜t⌝]
  have z := DirectTranslation.Model.eval_varEqual_iff (π := translation) (t := t)
    (ε := Empty.elim) (y := R) (x := ![Y])
  rw [Triples.Internal.same] at z
  have a : termVal ?[Y] ⌜t⌝ = t.valb ![Y] := termVal_quote t ![Y]
  rw [a]
  simpa [Matrix.constant_eq_singleton, Empty.eq_elim] using z

theorem agrees_seed (base : 𝗭 ⊆ T) (t : ClosedSemiterm ℒₒᵣ 1)
    (ht : IsSemiterm ℒₒᵣ 1 (⌜t⌝ : V)) : Agrees T ⌜t⌝ (compiled ht) := by
  have g : compiled ht = ⌜translation.varEqual t⌝ :=
    Bootstrapping.Semiformula.ext (by simpa [compiled] using! term_quote (V := V) t)
  have h := internal_provable_of_outer_provable (V := V)
    (Axiomatized.weakening base (seed_proof t))
  have e : numberFormula (⌜t⌝ : V) = ⌜Iteration.number (Encodable.encode t)⌝ := by
    rw [Semiterm.empty_quote_eq_encode]
    exact Bootstrapping.Semiformula.ext (numCode_quote _)
  rw [Agrees, ← tprovable_iff_provable, g, numAt, e]
  simp only [seed, LogicalConnective.iff, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at h
  simpa [atOne, atThree, Bootstrapping.Semiformula.substs_substs, LogicalConnective.iff,
    Matrix.vecHead, Matrix.vecTail] using TProof.specialize₃! h (fv' 0) (fv' 1) (fv' (1+1))

theorem compiled_agrees (base : 𝗭 ⊆ T) {t : V} (ht : IsSemiterm ℒₒᵣ 1 t) :
    termShift ℒₒᵣ t = t → Agrees T t (compiled ht) := by
  induction ht using IsSemiterm.induction 𝚺 with
  | definable =>
    simp only [Agrees, LogicalConnective.iff, numAt, Bootstrapping.Semiformula.val_imp,
      Bootstrapping.Semiformula.val_and, Bootstrapping.Semiformula.val_substs, numberFormula,
      compiled]
    definability
  | bvar z hz =>
    intro _
    obtain rfl := lt_one_iff_eq_zero.mp hz
    exact agrees_seed base (#0 : ClosedSemiterm ℒₒᵣ 1) _
  | fvar x => simp
  | func k f v hf hv ih =>
    intro h
    rw [termShift_func hf hv.isUTerm, qqFunc_inj] at h
    have sh := (termShiftVec_eq_self_iff_forall hv.isUTerm).mp h.2.2
    rcases isFunc_iff_LOR.mp hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain rfl := IsSemitermVec.empty_iff.mp hv
      exact agrees_seed base (.func .zero ![]) _
    · obtain rfl := IsSemitermVec.empty_iff.mp hv
      exact agrees_seed base (.func .one ![]) _
    all_goals
      obtain ⟨x,y,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have hx := hv.nth (i := 0) (by simp)
      have hy := hv.nth (i := 1) (by simp)
      have ax := compiled_shift hx (sh _ (by simp))
      have ay := compiled_shift hy (sh _ (by simp))
      have dx := ih 0 (by simp) (sh _ (by simp))
      have dy := ih 1 (by simp) (sh _ (by simp))
      simp only [nth_adjoin_one, nth_adjoin_zero] at ax ay dx dy
    · have eq : compiled (IsSemiterm.func.mpr ⟨hf,hv⟩) =
          termCall (compiled hx) (compiled hy) .add := by
        apply Bootstrapping.Semiformula.ext
        rw [termCall_val]
        simp only [compiled, term_binary _ hf hv.isUTerm, binary]
        rw [ite_eq_left (by rfl)]
      rw [eq]
      simp only [nth_adjoin_one, nth_adjoin_zero]
      obtain ⟨P,hp,hP⟩ := produces_func base x y addIndex
      exact combine base hp (add_law hP) ax ay dx dy
    · have eq : compiled (IsSemiterm.func.mpr ⟨hf,hv⟩) =
          termCall (compiled hx) (compiled hy) .mul := by
        apply Bootstrapping.Semiformula.ext
        rw [termCall_val]
        simp only [compiled, term_binary _ hf hv.isUTerm, binary]
        rw [ite_eq_right (by change ((1 : ℕ) : V) ≠ 0; simp)]
      rw [eq]
      simp only [nth_adjoin_one, nth_adjoin_zero]
      obtain ⟨P,hp,hP⟩ := produces_func base x y mulIndex
      exact combine base hp (mul_law hP) ax ay dx dy

end Cardinals.Triples.UniformOmega
end
