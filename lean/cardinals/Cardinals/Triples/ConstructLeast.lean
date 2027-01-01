module

public import Cardinals.Triples.ConstructInternal

/-!
# First indices for internally coded binary relations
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

set_option maxHeartbeats 6000000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B M h D N T U X Y Z m l q z f y s I : V}

namespace Profile.Bottom.Restriction
open Profile.Matrix FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection

namespace LeastIndex
open OrdinalRun
variable {P : V → Prop} {G : V → V → V → Prop} {t : V}
variable {K : Interior P s a d b}

def entry : SetTheorySemisentence 3 :=
  let F := atDef Construct.enumeration
  f“y i x. !F i y”

def hit (t : V) := qqExs (qqAnd ⌜entry⌝ (atArgs t 2 0))
def prior (u : V) := qqExs (qqAnd (edgeAt 0 2) (atArgs u 0 1))
def first (u : V) := qqAnd (flipArgs u) (Matrix.deny (prior u))

def cost (t : V) :=
  let u := hit t
  (t+2)+(u+2)+(qqExs u+1)+(Bootstrapping.shift ℒₛₑₜ u+2)+(unaryCode u+1)+(first u+2)

theorem cost_def : ℒₒᵣ-function₁[V] cost := by
  have : ℒₒᵣ-function₂[V] (subst ℒₛₑₜ) :=
    FFL.FirstOrder.Defined.to_definable ⟨(subst.defined (L := ℒₛₑₜ) (V := V)).df⟩
  have : ℒₒᵣ-function₁[V] (Bootstrapping.shift ℒₛₑₜ) :=
    FFL.FirstOrder.Defined.to_definable ⟨(Bootstrapping.shift.defined (L := ℒₛₑₜ) (V := V)).df⟩
  unfold cost first prior flipArgs hit atArgs unaryCode
  definability

theorem hit_form (sf : IsSemiformula ℒₛₑₜ 2 t) : IsSemiformula ℒₛₑₜ 2 (hit t) := by
  have h := lt_add_one (2 : V)
  exact IsSemiformula.exs.mpr (IsSemiformula.and.mpr
    ⟨by rw [show (2+1 : V) = 3 by norm_num]; simpa using Sentence.quote_isSemiformula (V := V) entry,
     sf.subst (terms_at h (a0.trans h))⟩)

theorem prior_form (sf : IsSemiformula ℒₛₑₜ 2 u) : IsSemiformula ℒₛₑₜ 2 (prior u) := by
  have h := lt_add_one (2 : V)
  exact IsSemiformula.exs.mpr (IsSemiformula.and.mpr
    ⟨edge_form (a0.trans h) h,sf.subst (terms_at (a0.trans h) (a1.trans h))⟩)

theorem first_form (sf : IsSemiformula ℒₛₑₜ 2 u) : IsSemiformula ℒₛₑₜ 2 (first u) :=
  IsSemiformula.and.mpr ⟨flip_form sf,equiv_form (prior_form sf) (by simp)⟩

theorem three (x y z I k : V) :
    zget (prepend x (prepend y (prepend z I))) (k+(2+1)) = zget I k := by
  rw [← add_assoc,tl_addr,free_two]

theorem hit_read [K.Sets↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (R : K.Interpretation B G) (sf : IsSemiformula ℒₛₑₜ 2 t)
    (bd : t+2 ≤ B) (size : hit t+2 ≤ B) (I : V) (i x : K.Sets) :
    K.binary G (hit t) I i x ↔ ∃ y, At Construct.enumeration i y ∧ K.binary G t I x y := by
  obtain ⟨i,hi,rfl⟩ := K.presentation.onto i
  obtain ⟨x,hx,rfl⟩ := K.presentation.onto x
  have l := lt_add_one (2 : V)
  have f : IsSemiformula ℒₛₑₜ (2+1 : V) ⌜entry⌝ := by
    rw [show (2+1 : V) = 3 by norm_num]; simpa using Sentence.quote_isSemiformula (V := V) entry
  have g := sf.subst (terms_at l (a0.trans l))
  have d : qqAnd ⌜entry⌝ (atArgs t 2 0)+(2+1) ≤ B := bindBudget size (by simp [hit])
  rw [K.binary_obj R.truth (hit_form sf) size,Graph,hit,R.truth.exs _ _ _ size
    (IsSemiformula.and.mpr ⟨f,g⟩)]
  have read (y : V) (hy : Inside P a y) :
      G (qqAnd ⌜entry⌝ (atArgs t 2 0)) (2+1) (prepend y (prepend i (prepend x I))) ↔
      At Construct.enumeration (K.presentation.obj _ hi) (K.presentation.obj _ hy) ∧
      K.binary G t I (K.presentation.obj _ hx) (K.presentation.obj _ hy) := by
    have e : ((3 : ℕ) : V) = 2+1 := by norm_num
    have test := R.truth.read_standard entry (((one K.presentation hx I).push hi).push hy)
      (by rw [e]; exact subBudget d (by simp))
    rw [e] at test
    rw [R.truth.conj _ _ _ _ d f g,test,R.truth.atArgs_iff sf bd l (a0.trans l)
      (subBudget d (by simp)) (three y i x I),addr2,hd_addr,K.binary_obj R.truth sf bd]
    simp [entry,Graph]
  constructor
  · rintro ⟨y,hy,h⟩
    exact ⟨_,(read y hy).mp h⟩
  rintro ⟨y,h⟩
  obtain ⟨y,hy,rfl⟩ := K.presentation.onto y
  exact ⟨y,hy,(read y hy).mpr h⟩

theorem first_read (R : K.Interpretation B G) (sf : IsSemiformula ℒₛₑₜ 2 u)
    (bd : u+2 ≤ B) (size : first u+2 ≤ B) (I : V) (x i : K.Sets) :
    K.binary G (first u) I x i ↔ K.binary G u I i x ∧ ¬∃ j ∈ i, K.binary G u I j x := by
  obtain ⟨i,hi,rfl⟩ := K.presentation.onto i
  obtain ⟨x,hx,rfl⟩ := K.presentation.onto x
  have l := lt_add_one (2 : V)
  have f := edge_form (a0.trans l) l
  have g := sf.subst (terms_at (a0.trans l) (a1.trans l))
  have e : Matrix.deny (prior u)+2 ≤ B := subBudget size (by simp [first])
  have neg := denied R.truth (prior_form sf) e (prepend x (prepend i I))
  have d : qqAnd (edgeAt 0 2) (atArgs u 0 1)+(2+1) ≤ B :=
    bindBudget neg.1 (by simp [prior])
  rw [K.binary_obj R.truth (first_form sf) size,Graph,first,
    R.truth.conj _ _ _ _ size (flip_form sf) (equiv_form (prior_form sf) (by simp)),
    R.truth.flip sf bd (subBudget size (by simp [first])),neg.2,
    K.binary_obj R.truth sf bd,prior,R.truth.exs _ _ _ neg.1 (IsSemiformula.and.mpr ⟨f,g⟩)]
  apply and_congr Iff.rfl
  apply not_congr
  have read (j : V) (hj : Inside P a j) :
      G (qqAnd (edgeAt 0 2) (atArgs u 0 1)) (2+1) (prepend j (prepend x (prepend i I))) ↔
      K.presentation.obj _ hj ∈ K.presentation.obj _ hi ∧
      K.binary G u I (K.presentation.obj _ hj) (K.presentation.obj _ hx) := by
    rw [R.truth.conj _ _ _ _ d f g,R.truth.edge (a0.trans l) l (subBudget d (by simp)),
      R.truth.atArgs_iff sf bd (a0.trans l) (a1.trans l) (subBudget d (by simp)) (three j x i I),
      hd_addr,addr2,addr1,K.presentation.obj_mem,K.binary_obj R.truth sf bd]
    rfl
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨_,(read j hj).mp h⟩
  rintro ⟨j,h⟩
  obtain ⟨j,hj,rfl⟩ := K.presentation.onto j
  exact ⟨j,hj,(read j hj).mpr h⟩

end LeastIndex
end Profile.Bottom.Restriction
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
