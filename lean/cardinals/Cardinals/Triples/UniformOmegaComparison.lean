module

public import Cardinals.Triples.UniformOmegaQF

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

variable {x y : V}


theorem rel_matches (base : 𝗭 ⊆ T) (hx : IsSemiterm ℒₒᵣ 1 x)
    (hy : IsSemiterm ℒₒᵣ 1 y) (sx : termShift ℒₒᵣ x = x) (sy : termShift ℒₒᵣ y = y)
    (r : (ℒₒᵣ).Rel 2)
    (hb : (ℒₒᵣ).IsSemisentence (1 : V) (^rel 2 ⌜r⌝ ?[x,y])) :
    Checks T (^rel (2 : V) ⌜r⌝ ?[x,y]) boundedCode ∧
      MatchesAt T (^rel (2 : V) ⌜r⌝ ?[x,y]) (matrixBody hb) := by
  refine ⟨checks_rel base (checks_term base hx sx) (checks_term base hy sy) r, ?_⟩
  have e : matrixBody hb = atomCall (compiled hx) (compiled hy) r := by
    apply Bootstrapping.Semiformula.ext
    have hv : IsUTermVec ℒₒᵣ (2 : V) ?[x,y] := by simp [hx.isUTerm, hy.isUTerm]
    have hr : (ℒₒᵣ).IsRel (2 : V) ⌜r⌝ := by simpa using codeIn_rel_quote (V := V) r
    simp only [matrixBody, direct_rel _ hr hv, atomCall_val,
      atomicCode, compiled, nth_adjoin_zero, nth_adjoin_one]
    cases r
    · rw [ite_eq_left (by rfl)]
    · rw [ite_eq_right (by change ((1 : ℕ) : V) ≠ 0; simp)]
  rw [e, MatchesAt, ← tprovable_iff_provable]
  exact tracks_rel base hx hy sx sy r 0 1

theorem nrel_matches (base : 𝗭 ⊆ T) (hx : IsSemiterm ℒₒᵣ 1 x)
    (hy : IsSemiterm ℒₒᵣ 1 y) (sx : termShift ℒₒᵣ x = x) (sy : termShift ℒₒᵣ y = y)
    (r : (ℒₒᵣ).Rel 2)
    (hb : (ℒₒᵣ).IsSemisentence (1 : V) (^nrel 2 ⌜r⌝ ?[x,y])) :
    Checks T (^nrel (2 : V) ⌜r⌝ ?[x,y]) boundedCode ∧
      MatchesAt T (^nrel (2 : V) ⌜r⌝ ?[x,y]) (matrixBody hb) := by
  refine ⟨checks_nrel base (checks_term base hx sx) (checks_term base hy sy) r, ?_⟩
  have e : matrixBody hb = ∼atomCall (compiled hx) (compiled hy) r := by
    apply Bootstrapping.Semiformula.ext
    have hv : IsUTermVec ℒₒᵣ (2 : V) ?[x,y] := by simp [hx.isUTerm, hy.isUTerm]
    have hr : (ℒₒᵣ).IsRel (2 : V) ⌜r⌝ := by simpa using codeIn_rel_quote (V := V) r
    simp only [matrixBody, direct_nrel _ hr hv, Bootstrapping.Semiformula.val_neg, atomCall_val,
      atomicCode, compiled, nth_adjoin_zero, nth_adjoin_one]
    cases r
    · rw [ite_eq_left (by rfl)]
    · rw [ite_eq_right (by change ((1 : ℕ) : V) ≠ 0; simp)]
  rw [e, MatchesAt, ← tprovable_iff_provable]
  exact tracks_nrel base hx hy sx sy r 0 1

theorem qf_induction (base : 𝗭 ⊆ T) {n b : V} (h : IsSemiformula ℒₒᵣ n b) :
    n = 1 → binders b = 0 → ∀ hb : (ℒₒᵣ).IsSemisentence 1 b,
      Checks T b boundedCode ∧ MatchesAt T b (matrixBody hb) := by
  induction h using IsSemiformula.induction1 𝚺 with
  | definable =>
    simp only [Checks, MatchesAt, matrixBody, atVar, numAt, numberFormula,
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
    · exact rel_matches base ha ht sa st .eq hb
    · exact rel_matches base ha ht sa st .lt hb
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
    · exact nrel_matches base ha ht sa st .eq hb
    · exact nrel_matches base ha ht sa st .lt hb
  | verum n =>
    intro _ _ hb
    have e : matrixBody hb = ⊤ := Bootstrapping.Semiformula.ext (direct_verum _)
    rw [e]
    exact top_matches base
  | falsum n =>
    intro _ _ hb
    have e : matrixBody hb = ⊥ := Bootstrapping.Semiformula.ext (direct_falsum _)
    rw [e]
    exact bot_matches base
  | and n p q hp hq ih jh =>
    intro hn hz hb
    have he := Language.IsSemisentence.and_iff.mp hb
    have h : binders p + binders q = 0 := by
      simpa [binders, binderTest, hp.isUFormula, hq.isUFormula] using hz
    have ⟨ha,hd⟩ : binders p = 0 ∧ binders q = 0 := by simpa using h
    obtain ⟨a,b⟩ := ih hn ha he.1
    obtain ⟨c,d⟩ := jh hn hd he.2
    have e : matrixBody hb = matrixBody he.1 ⋏ matrixBody he.2 :=
      Bootstrapping.Semiformula.ext (direct_and 1 hp.isUFormula hq.isUFormula)
    rw [e]
    exact matches_and base a c (body_shift _) (body_shift _) b d
  | or n p q hp hq ih jh =>
    intro hn hz hb
    have he := Language.IsSemisentence.or_iff.mp hb
    have h : binders p + binders q = 0 := by
      simpa [binders, binderTest, hp.isUFormula, hq.isUFormula] using hz
    have ⟨ha,hd⟩ : binders p = 0 ∧ binders q = 0 := by simpa using h
    obtain ⟨a,b⟩ := ih hn ha he.1
    obtain ⟨c,d⟩ := jh hn hd he.2
    have e : matrixBody hb = matrixBody he.1 ⋎ matrixBody he.2 :=
      Bootstrapping.Semiformula.ext (direct_or 1 hp.isUFormula hq.isUFormula)
    rw [e]
    exact matches_or base a c (body_shift _) (body_shift _) b d
  | all n p hp ih =>
    simp [binders, binderTest, hp.isUFormula]
  | exs n p hp ih =>
    simp [binders, binderTest, hp.isUFormula]

theorem matrix_imp_qf (base : 𝗭 ⊆ T) {b : V} (hb : (ℒₒᵣ).IsSemisentence 1 b)
    (hq : binders b = 0) : Provable T (matrixImp ⌜assertion⌝ b) :=
  matrix_of_tracks base (body_shift hb) rfl
    ((qf_induction base hb.isSemiformula rfl hq hb).2.tracks (body_shift hb))

end Cardinals.Triples.UniformOmega
end
