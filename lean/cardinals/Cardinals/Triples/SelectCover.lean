module

public import Cardinals.Triples.SelectReadRow
public import Cardinals.Triples.SelectReflect
public import Cardinals.Triples.ClauseUniversal

/-!
# Reflecting actual membership covers into the smaller region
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {P : V → Prop}

/-- At the innermost quantifier the variables are y, the collecting
row, the region marker, and the bound t, in that order. -/
def rangeClause : V := qqOr (qqNRel 2 0 ?[qqBvar 0,qqBvar 3]) (edgeAt 0 1)
def rangeBody : V := qqAnd (underAt 0 1) (qqAll rangeClause)
def rangeCode : V := qqExs rangeBody

theorem range_clause_form : IsSemiformula ℒₛₑₜ (1+1+1+1 : V) rangeClause :=
  IsSemiformula.or.mpr ⟨IsSemiformula.nrel.mpr ⟨binary_rel (.inl rfl),terms_at lt4slot thirdSlot⟩,
    edge_form lt4slot (Syntax.lt1.trans lt24slot)⟩

theorem range_body_form : IsSemiformula ℒₛₑₜ (1+1+1 : V) rangeBody := by
  have h := (lt_add_one (1 : V)).trans (lt_add_one _)
  refine IsSemiformula.and.mpr ⟨under_form (_root_.zero_lt_one.trans h) h,?_⟩
  simpa using range_clause_form (V := V)

theorem Compositional.range_clause (sat : Compositional N P)
    (bd : rangeClause+(1+1+1+1) ≤ N) (y r d i : V) :
    P ⟪rangeClause,1+1+1+1,prepend y (prepend r (prepend d (prepend i 0)))⟫ ↔
      (interp P 0 y i → interp P 1 y r) := by
  have h1 := Syntax.lt1.trans (lt24slot (V := V))
  have sf := IsSemiformula.nrel.mpr ⟨binary_rel (.inl rfl),terms_at (V := V) lt4slot thirdSlot⟩
  have e : zget (prepend y (prepend r (prepend d (prepend i 0)))) 3 = i := by
    rw [show (3 : V) = 2+1 by norm_num,tl_addr,addr2]
  unfold rangeClause at bd ⊢
  rw [sat.booleans.disj _ _ _ _ bd sf (edge_form lt4slot h1),
    sat.atoms.nrel _ _ _ _ _ (binary_rel (.inl rfl)) (terms_at lt4slot thirdSlot) (subBudget bd (by simp)),
    sat.edge lt4slot h1 (subBudget bd (by simp)),addr1,hd_addr,imp_iff_not_or]
  simp only [nth_adjoin_zero,nth_adjoin_one,addrVal,bound_position,hd_addr,e]

theorem Compositional.range_iff (sat : Compositional N P)
    (bd : rangeCode+(1+1) ≤ N) (i d : V) :
    P ⟪rangeCode,1+1,prepend d (prepend i 0)⟫ ↔ ∃ r, RangeRow P i d r := by
  have body : rangeBody+(1+1+1) ≤ N := bindBudget bd (by simp [rangeCode])
  have al : qqAll rangeClause+(1+1+1) ≤ N := subBudget body (by simp [rangeBody])
  have ok : IsSemiformula ℒₛₑₜ (1+1+1 : V) (qqAll rangeClause) := by
    simpa using range_clause_form (V := V)
  have h1 := (lt_add_one (1 : V)).trans (lt_add_one _)
  have h0 := _root_.zero_lt_one.trans h1
  refine (sat.quantifiers.exs _ _ _ bd range_body_form).trans (exists_congr fun r => ?_)
  unfold rangeBody at body ⊢
  rw [sat.booleans.conj _ _ _ _ body (under_form h0 h1) ok,
    sat.under h0 h1 (subBudget body (by simp)),addr1,hd_addr,
    sat.quantifiers.all _ _ _ al range_clause_form]
  exact and_congr Iff.rfl (forall_congr' fun y =>
    sat.range_clause (bindBudget al (by simp)) y r d i)

def RangeRows (P : V → Prop) (a : V) := ∀ i, interp P 0 i a → ∃ r, RangeRow P i a r

theorem Realized.range_rows (real : Realized R ar N D (cutCondition s) P)
    (sat : Compositional N P) (size : Enough D N) (fwd : Forward R) (room : probesFit N)
    (top : qqVerum+(0+1+1) ≤ N) (bd : rangeCode+(1+1) ≤ N) : RangeRows P (s+1) := by
  intro i old
  let t := s+1+1+1+(i+1)
  have hi : i < t := (lt_add_one _).trans_le le_add_self
  have hd : s+1+1 < t := (lt_add_one _).trans_le le_self_add
  obtain ⟨Q,truth,row,agree⟩ := real.temporary_range size fwd room top hi old
  have fit : fitsAt N rangeCode (1+1) :=
    ⟨bd,by simpa [rangeCode] using range_body_form (V := V)⟩
  have lo := ((zero_below (zero_le.trans_lt hi)).cons hi).cons hd
  have empty : OldArgs P (s+1) 0 := by
    intro j
    rw [zget_far zero_le]
    exact (real.regions fwd room).numbers 0 zero_le
  apply (sat.range_iff bd i _).mp
  apply (real.agrees_below fwd room _ _ _ fit (empty.cons old)).mpr
  exact (agree _ (fit.legal lo)).mpr ((truth.range_iff bd i _).mpr ⟨_,row⟩)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
