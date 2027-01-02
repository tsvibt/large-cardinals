module

public import Cardinals.Triples.UniformOmegaLaw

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

def ready (P : SetTheorySemisentence 3) (a b c i k : V) :=
  (((atOne dom0 a ⋏ atOne dom0 b) ⋏
    (atOne dom0 c ⋏ (atOne dom0 i ⋏ atOne dom0 k))) ⋏
    (atThree P a b c ⋏ (atOne validTerm a ⋏ atOne validTerm b)))

variable {P : SetTheorySemisentence 3} {f : (ℒₒᵣ).Func 2}

theorem typed_internal (base : 𝗭 ⊆ T) (d : 𝗭 ⊢ typedRule P) (a b c i k : V) :
    U ⊢ ready P a b c i k 🡒 atOne validTerm c := by
  have h := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base d)
  simp only [typedRule, gate, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at h
  simpa [ready, atOne, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using specFive h a b c i k

theorem value_internal (base : 𝗭 ⊆ T) (d : 𝗭 ⊢ valueRule P f) (a b c i k : V) :
    U ⊢ ready P a b c i k 🡒
      (call (evalOperand i a) (evalOperand i b) (applyOp (operation f) k) 🡘
        atThree evalGraph k i c) := by
  have h := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base d)
  simp only [valueRule, law, gate, testPair, LogicalConnective.iff, LCWQIsoGödelQuote.all,
    LCWQIsoGödelQuote.imply, LCWQIsoGödelQuote.and, typed_sub] at h
  simpa [ready, atOne, atThree, call, applyOp, evalOperand, LogicalConnective.iff,
    Bootstrapping.Semiformula.substs_substs, SemitermVec.q,
    Matrix.vecHead, Matrix.vecTail] using specFive h a b c i k

theorem chain_under {C A B D : Frm 0} (p : U ⊢ C 🡒 (A 🡘 B)) (q : U ⊢ C 🡒 (B 🡘 D)) :
    U ⊢ C 🡒 (A 🡘 D) := by
  apply CK_of_C_of_C
  · apply CC_of_CK
    exact C_trans (CK_of_C_of_C (C_trans and₁ C_id) (CK_of_CC (C_trans p and₁)))
      (CK_of_CC (C_trans q and₁))
  · apply CC_of_CK
    exact C_trans (CK_of_C_of_C (C_trans and₁ C_id) (CK_of_CC (C_trans q and₂)))
      (CK_of_CC (C_trans p and₂))

variable {A B : Bootstrapping.Semiformula V ℒₛₑₜ 2} {x y z : V}

theorem ready_intro (base : 𝗭 ⊆ T) (p : Computes P x y z T)
    (ha : A.shift = A) (hb : B.shift = B) (dx : Agrees T x A) (dy : Agrees T y B)
    {C : Frm 0} {a b c i k : V}
    (hx : U ⊢ C 🡒 numAt x a) (hy : U ⊢ C 🡒 numAt y b) (hz : U ⊢ C 🡒 numAt z c)
    (hi : U ⊢ C 🡒 atOne dom0 i) (hk : U ⊢ C 🡒 atOne dom0 k) :
    U ⊢ C 🡒 ready P a b c i k :=
  CK_of_C_of_C (CK_of_C_of_C
    (CK_of_C_of_C (C_trans hx (numAt_mem base x a)) (C_trans hy (numAt_mem base y b)))
    (CK_of_C_of_C (C_trans hz (numAt_mem base z c)) (CK_of_C_of_C hi hk)))
    (CK_of_C_of_C (p.use hx hy hz)
      (CK_of_C_of_C (dx.valid ha hi hx) (dy.valid hb hi hy)))

theorem combine_at (base : 𝗭 ⊆ T) (p : Computes P x y z T)
    (d : (𝗭 ⊢ typedRule P) ∧ (𝗭 ⊢ valueRule P f))
    (ha : A.shift = A) (hb : B.shift = B) (dx : Agrees T x A) (dy : Agrees T y B)
    {C : Frm 0} {a b c i k : V}
    (hx : U ⊢ C 🡒 numAt x a) (hy : U ⊢ C 🡒 numAt y b) (hz : U ⊢ C 🡒 numAt z c)
    (hi : U ⊢ C 🡒 atOne dom0 i) (hk : U ⊢ C 🡒 atOne dom0 k) :
    U ⊢ C 🡒 (atOne validTerm c ⋏
      (call (operand A i) (operand B i) (applyOp (operation f) k) 🡘 atThree evalGraph k i c)) := by
  have h := ready_intro base p ha hb dx dy hx hy hz hi hk
  exact CK_of_C_of_C (C_trans h (typed_internal base d.1 a b c i k))
    (chain_under (call_congr (dx.replace ha hi hx 0) (dy.replace hb hi hy 1))
      (C_trans h (value_internal base d.2 a b c i k)))

theorem combine (base : 𝗭 ⊆ T) (p : Computes P x y z T)
    (d : (𝗭 ⊢ typedRule P) ∧ (𝗭 ⊢ valueRule P f))
    (ha : A.shift = A) (hb : B.shift = B) (dx : Agrees T x A) (dy : Agrees T y B) :
    Agrees T z (termCall A B f) := by
  rw [Agrees, ← tprovable_iff_provable, termCall_open]
  apply withNumber base x
  apply withNumber base y
  simp only [Bootstrapping.Semiformula.shift_and, Bootstrapping.Semiformula.shift_iff,
    shift_numAt, shift_one, shift_three, shift_call, shift_operand, shift_applyOp, ha, hb]
  exact combine_at base p d ha hb dx dy (C_trans and₁ and₂) and₂
    (C_trans and₁ (C_trans and₁ (C_trans and₂ and₁))) (C_trans and₁ (C_trans and₁ and₁))
    (C_trans and₁ (C_trans and₁ (C_trans and₂ and₂)))

end Cardinals.Triples.UniformOmega
end
