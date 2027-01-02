module

public import Cardinals.Triples.UniformOmegaBounded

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

open Bootstrapping.Arithmetic

/-- The satisfaction obligation at a quantified root. The body can have
arbitrary internal depth. No assumption about a proof of the direct
translation is made. -/
def RootCase (T : SetTheory) [T.Presentation 𝚺 1] (ctor : V → V) :=
  ∀ p : V, IsBounded (ctor p) → ∀ hb : (ℒₒᵣ).IsSemisentence 1 (ctor p),
    MatchesAt T (ctor p) (matrixBody hb)

theorem matches_of_roots (base : 𝗭 ⊆ T)
    (univ : RootCase T (qqAll : V → V)) (exist : RootCase T (qqExs : V → V))
    {n b : V} (h : IsSemiformula ℒₒᵣ n b) :
    n = 1 → IsBounded b → ∀ hb : (ℒₒᵣ).IsSemisentence 1 b,
      MatchesAt T b (matrixBody hb) := by
  induction h using IsSemiformula.induction1 𝚺 with
  | definable =>
    simp only [MatchesAt, matrixBody, atVar, numAt, numberFormula,
      Bootstrapping.Semiformula.val_imp, Bootstrapping.Semiformula.val_and,
      Bootstrapping.Semiformula.val_substs]
    definability
  | rel n k r v hr hv =>
    intro hn _ hb
    subst n
    have e := hb.shift_eq
    rw [shift_rel hr hv.isUTerm, qqRel_inj] at e
    have sh := (termShiftVec_eq_self_iff_forall hv.isUTerm).mp e.2.2
    have hk := (isRel_iff_LOR.mp hr).elim And.left And.left
    subst k
    obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
    have ha := hv.nth (i := 0) (by simp)
    have ht := hv.nth (i := 1) (by simp)
    have sa := sh 0 (by simp)
    have st := sh 1 (by simp)
    simp only [nth_adjoin_zero, nth_adjoin_one] at ha ht sa st
    rcases isRel_iff_LOR.mp hr with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (rel_matches base ha ht sa st .eq hb).2
    · exact (rel_matches base ha ht sa st .lt hb).2
  | nrel n k r v hr hv =>
    intro hn _ hb
    subst n
    have e := hb.shift_eq
    rw [shift_nrel hr hv.isUTerm, qqNRel_inj] at e
    have sh := (termShiftVec_eq_self_iff_forall hv.isUTerm).mp e.2.2
    have hk := (isRel_iff_LOR.mp hr).elim And.left And.left
    subst k
    obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
    have ha := hv.nth (i := 0) (by simp)
    have ht := hv.nth (i := 1) (by simp)
    have sa := sh 0 (by simp)
    have st := sh 1 (by simp)
    simp only [nth_adjoin_zero, nth_adjoin_one] at ha ht sa st
    rcases isRel_iff_LOR.mp hr with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (nrel_matches base ha ht sa st .eq hb).2
    · exact (nrel_matches base ha ht sa st .lt hb).2
  | verum n =>
    intro _ _ hb
    have e : matrixBody hb = ⊤ := Bootstrapping.Semiformula.ext (direct_verum _)
    rw [e]
    exact (top_matches base).2
  | falsum n =>
    intro _ _ hb
    have e : matrixBody hb = ⊥ := Bootstrapping.Semiformula.ext (direct_falsum _)
    rw [e]
    exact (bot_matches base).2
  | and n p q hp hq ih jh =>
    intro hn hz hb
    have he := Language.IsSemisentence.and_iff.mp hb
    obtain ⟨pa,pb⟩ := IsBounded.and_iff.mp hz
    have e : matrixBody hb = matrixBody he.1 ⋏ matrixBody he.2 :=
      Bootstrapping.Semiformula.ext (direct_and 1 hp.isUFormula hq.isUFormula)
    rw [e]
    exact (matches_and base (checks_bounded base pa hp.isUFormula)
      (checks_bounded base pb hq.isUFormula) (body_shift _) (body_shift _)
      (ih hn pa he.1) (jh hn pb he.2)).2
  | or n p q hp hq ih jh =>
    intro hn hz hb
    have he := Language.IsSemisentence.or_iff.mp hb
    obtain ⟨pa,pb⟩ := IsBounded.or_iff.mp hz
    have e : matrixBody hb = matrixBody he.1 ⋎ matrixBody he.2 :=
      Bootstrapping.Semiformula.ext (direct_or 1 hp.isUFormula hq.isUFormula)
    rw [e]
    exact (matches_or base (checks_bounded base pa hp.isUFormula)
      (checks_bounded base pb hq.isUFormula) (body_shift _) (body_shift _)
      (ih hn pa he.1) (jh hn pb he.2)).2
  | all n p _ _ => exact fun _ => univ p
  | exs n p _ _ => exact fun _ => exist p

theorem matrix_imp_of_roots (base : 𝗭 ⊆ T)
    (univ : RootCase T (qqAll : V → V)) (exist : RootCase T (qqExs : V → V))
    {b : V} (hb : (ℒₒᵣ).IsSemisentence 1 b) (hd : IsBounded b) :
    Provable T (matrixImp ⌜assertion⌝ b) :=
  matrix_of_tracks base (body_shift hb) rfl
    ((matches_of_roots base univ exist hb.isSemiformula rfl hd hb).tracks (body_shift hb))

theorem forward_of_roots (base : 𝗭 ⊆ T)
    (roots : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      RootCase T (qqAll : M → M) ∧ RootCase T (qqExs : M → M)) :
    𝗣𝗔 ⊢ forwardComparison T := by
  apply Arithmetic.complete.{0}
  intro M _ _
  rw [forwardComparison_iff]
  intro b hb hbd hd
  exact (matrix_imp_at base hb hd).mpr
    (matrix_imp_of_roots base (roots M).1 (roots M).2 hb hbd)

end Cardinals.Triples.UniformOmega
end
