module

public import Cardinals.Triples.SepDual
public import Cardinals.Triples.SchemaBodies

/-!
# Placement of the unary parameterized formula in the Separation axiom
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Matrix

variable {Dom : V → Prop}
variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}
variable {t : V}

open Cardinals.Triples.Reflection

private theorem mem01_code : (⌜mem01⌝ : V) =
    qqRel 2 1 ?[qqBvar 0,qqBvar 1] := by
  change qqRel ((2 : ℕ) : V) ((1 : ℕ) : V) ?[qqBvar ((0 : ℕ) : V),qqBvar ((1 : ℕ) : V)] = _
  simp

private theorem mem02_code : (⌜mem02⌝ : V) =
    qqRel 2 1 ?[qqBvar 0,qqBvar 2] := by
  change qqRel ((2 : ℕ) : V) ((1 : ℕ) : V) ?[qqBvar ((0 : ℕ) : V),qqBvar ((2 : ℕ) : V)] = _
  simp

private theorem oneInThree_code : (oneInThree : V) = ?[qqBvar 0] := by
  rw [oneInThree,vecCode,← Semiterm.quote_eq_encode']
  change (?[qqBvar ((0 : ℕ) : V)] : V) = _
  simp

def placed (t : V) : V := subst ℒₛₑₜ ?[qqBvar 0] t

def condition (t : V) : V :=
  equivCode (edgeAt 0 1) (qqAnd (edgeAt 0 2) (placed t))

theorem sep_eq (t : V) : sepCode t = qqAll (qqExs (qqAll (condition t))) := by
  rw [sepCode,mem01_code,mem02_code,oneInThree_code]
  rfl

theorem small2 : (2 : V) < 0+1+1+1 := by
  rw [show (0 : V)+1+1+1 = 3 by norm_num]
  exact Syntax.lt2

theorem small1 : (1 : V) < 0+1+1+1 := Syntax.lt1.trans small2
theorem small0 : (0 : V) < 0+1+1+1 := Syntax.lt0.trans small1

theorem singleVec : IsSemitermVec ℒₛₑₜ (1 : V) (0+1+1+1) ?[qqBvar 0] := by
  simp only [IsSemitermVec.iff]
  exact ⟨by simp,fun i hi => by
    have : i = 0 := by simpa using hi
    subst i
    rw [nth_adjoin_zero]
    exact IsSemiterm.bvar.mpr small0⟩

theorem placed_form (sf : IsSemiformula ℒₛₑₜ 1 t) :
    IsSemiformula ℒₛₑₜ (0+1+1+1) (placed t) := sf.subst singleVec

theorem condition_form (sf : IsSemiformula ℒₛₑₜ 1 t) :
    IsSemiformula ℒₛₑₜ (0+1+1+1) (condition t) :=
  equiv_form (edge_form small0 small1) (IsSemiformula.and.mpr
    ⟨edge_form small0 small2,placed_form sf⟩)

theorem Truth.edge (sat : Truth N E S Dom) (hi : i < n) (hj : j < n)
    (bd : edgeAt i j+n ≤ N) (I : V) :
    S (edgeAt i j) n I ↔ Member E (zget I i) (zget I j) := by
  have h := sat.rel _ _ _ _ I (binary_rel (.inr rfl)) (terms_at hi hj) bd
  simpa [addrVal,bound_position,edgeAt,Interpreted] using h

theorem Truth.placed_iff (sat : Truth N E S Dom) (sf : IsSemiformula ℒₛₑₜ 1 t)
    (bd : t+1 ≤ N) (pb : placed t+(0+1+1+1) ≤ N) (i y x I : V) :
    S (placed t) (0+1+1+1) (prepend i (prepend y (prepend x I))) ↔ S t 1 (prepend i I) := by
  refine sat.substitute (I := prepend i I) (J := prepend i (prepend y (prepend x I)))
    ?_ (.inl ?_) singleVec sf bd pb
  · intro j hj
    have : j = 0 := by simpa using hj
    subst j
    rw [nth_adjoin_zero,addrVal,bound_position,hd_addr,hd_addr]
  intro j
  rw [← add_assoc,← add_assoc,← add_assoc,add_zero,tl_addr,tl_addr,tl_addr,tl_addr]

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
