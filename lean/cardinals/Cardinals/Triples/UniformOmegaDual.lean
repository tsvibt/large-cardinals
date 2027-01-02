module

public import Cardinals.Triples.UniformOmegaAtoms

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

def dualRule (P : SetTheorySemisentence 3) (r : (ℒₒᵣ).Rel 2) :=
  law P (relation r ⇜ ![#0,#1]) (∼(sat ⇜ ![#3,#2]))

variable {P : SetTheorySemisentence 3} {r : (ℒₒᵣ).Rel 2}

theorem ne_law
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^≠ b) : 𝗭 ⊢ dualRule P .eq := by
  apply law_proof
  intro W a b c y t hp ha hb
  rw [h W a b c hp]
  simp [relation,
    show translation.rel .eq = Omega.rel .eq from rfl, Omega.rel,
    Semiformula.Operator.val, sat_iff, BoundedSatisfied.neq_iff ha hb,
    -DirectTranslation.Model.val_inj_iff, Omega.Internal.eq_iff_val]
  rfl

theorem nlt_law
    (h : ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) →
      c = a ^≮ b) : 𝗭 ⊢ dualRule P .lt := by
  apply law_proof
  intro W a b c y t hp ha hb
  rw [h W a b c hp]
  simp [relation,
    show translation.rel .lt = Omega.rel .lt from rfl, Omega.rel,
    Semiformula.Operator.val, sat_iff, BoundedSatisfied.nlt_iff ha hb,
    Omega.Internal.lt_iff]
  rfl

theorem dual_internal (base : 𝗭 ⊆ T) (d : 𝗭 ⊢ dualRule P r) (a b c i : V) :
    U ⊢ ready P a b c i i 🡒
      (call (evalOperand i a) (evalOperand i b) ⌜relation r⌝ 🡘 ∼atTwo sat i c) := by
  have h := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base d)
  simp only [dualRule, law, gate, testPair, LogicalConnective.iff, LCWQIsoGödelQuote.all,
    LCWQIsoGödelQuote.imply, LCWQIsoGödelQuote.and, LCWQIsoGödelQuote.neg, typed_sub] at h
  have e : (⌜relation r⌝ : Frm 2).subst ![bv' 0,bv' 1] = (⌜relation r⌝ : Frm 2) := by
    apply Bootstrapping.Semiformula.subst_eq_self
    intro j
    exact Fin.cases rfl (fun k => by rw [Fin.fin_one_eq_zero k]; rfl) j
  simpa [ready, atOne, atTwo, atThree, call, evalOperand, LogicalConnective.iff,
    Bootstrapping.Semiformula.substs_substs, SemitermVec.q, e,
    Matrix.vecHead, Matrix.vecTail] using specFive h a b c i i

variable {x y z : V} {A B : Bootstrapping.Semiformula V ℒₛₑₜ 2}

theorem tracks_dual (base : 𝗭 ⊆ T) (p : Computes P x y z T) (d : 𝗭 ⊢ dualRule P r)
    (ha : A.shift = A) (hb : B.shift = B) (dx : Agrees T x A) (dy : Agrees T y B) :
    Tracks T z (∼atomCall A B r) := by
  intro i j
  rw [atVar, Bootstrapping.Semiformula.substs_neg, atomCall_open]
  apply withNumber base x
  apply withNumber base y
  simp only [Bootstrapping.Semiformula.shift_and, shift_numAt, shift_one, shift_two,
    Bootstrapping.Semiformula.shift_neg, shift_call, shift_operand, closed_shift, ha, hb]
  suffices ∀ (C : Frm 0) (u v a b : V),
      (U ⊢ C 🡒 atOne dom0 u) →
      (U ⊢ C 🡒 ∼call (operand A u) (operand B u) ⌜relation r⌝) →
      (U ⊢ C 🡒 numAt z v) → (U ⊢ C 🡒 numAt x a) → (U ⊢ C 🡒 numAt y b) →
      (U ⊢ C 🡒 atTwo sat u v) from
    this _ _ _ _ _ (C_trans and₁ (C_trans and₁ (C_trans and₁ and₁)))
      (C_trans and₁ (C_trans and₁ (C_trans and₁ and₂)))
      (C_trans and₁ (C_trans and₁ and₂)) (C_trans and₁ and₂) and₂
  intro C u v a b hi h hz hx hy
  have g := ready_intro base p ha hb dx dy hx hy hz hi hi
  have f := chain_under (call_congr (dx.replace ha hi hx 0) (dy.replace hb hi hy 1))
    (C_trans g (dual_internal base d a b v u))
  exact C_trans (CK_of_C_of_C (C_trans (C_trans f and₂) CCNCN') h) (CK_of_CC C_id)

theorem tracks_nrel (base : 𝗭 ⊆ T) (hx : IsSemiterm ℒₒᵣ 1 x)
    (hy : IsSemiterm ℒₒᵣ 1 y) (sx : termShift ℒₒᵣ x = x) (sy : termShift ℒₒᵣ y = y)
    (r : (ℒₒᵣ).Rel 2) :
    Tracks T (qqNRel (2 : V) ⌜r⌝ ?[x,y]) (∼atomCall (compiled hx) (compiled hy) r) := by
  have dx := compiled_agrees base hx sx
  have dy := compiled_agrees base hy sy
  have ax := compiled_shift hx sx
  have ay := compiled_shift hy sy
  cases r
  · obtain ⟨P,p,h⟩ := produces_nrel base x y eqIndex
    exact tracks_dual base p (ne_law h) ax ay dx dy
  · obtain ⟨P,p,h⟩ := produces_nrel base x y ltIndex
    exact tracks_dual base p (nlt_law h) ax ay dx dy

theorem matrix_imp_nrel (base : 𝗭 ⊆ T) (hx : IsSemiterm ℒₒᵣ 1 x)
    (hy : IsSemiterm ℒₒᵣ 1 y) (sx : termShift ℒₒᵣ x = x) (sy : termShift ℒₒᵣ y = y)
    (r : (ℒₒᵣ).Rel 2) :
    Provable T (matrixImp ⌜assertion⌝ (qqNRel (2 : V) ⌜r⌝ ?[x,y])) := by
  refine matrix_of_tracks base ?_ ?_ (tracks_nrel base hx hy sx sy r)
  · simp [atomCall, Bootstrapping.Semiformula.shift_substs, closed_shift,
      compiled_shift hx sx, compiled_shift hy sy]
  · have hv : IsUTermVec ℒₒᵣ (2 : V) ?[x,y] := by simp [hx.isUTerm, hy.isUTerm]
    have hr : (ℒₒᵣ).IsRel (2 : V) ⌜r⌝ := by simpa using codeIn_rel_quote (V := V) r
    rw [direct_nrel _ hr hv, Bootstrapping.Semiformula.val_neg, atomCall_val]
    simp only [atomicCode, compiled, nth_adjoin_zero, nth_adjoin_one]
    cases r
    · rw [ite_eq_left (by rfl)]
    · rw [ite_eq_right (by change ((1 : ℕ) : V) ≠ 0; simp)]

end Cardinals.Triples.UniformOmega
end
