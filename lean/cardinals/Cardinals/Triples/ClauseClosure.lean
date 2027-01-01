module

public import Cardinals.Triples.ClauseTransfer

/-!
# Every parameter of a realized structure admits separation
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

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m a}
    {P : V → Prop}

theorem Realized.active (real : Realized R ar N D C P)
    (tc : Test R ar N D C) (size : Enough D N) (i : V) :
    ∃ v, Active R ar N D (C.more le_rfl (show a ≤ a+i from le_self_add)) v ∧
      ∀ z, Tokens.Legal N (a+i) z → (P z ↔ Tokens.sat N (a+i) v ⟪z,0⟫) := by
  obtain ⟨M,b,F₀,Y,run,h,path,view⟩ := real i 0 0
  let v := Tokens.frame D b F₀.col F₀.names
  refine ⟨v,⟨size,⟨tc.more le_self_add⟩,⟨M,D,b,F₀,Y,rfl,run,h,by simpa using path⟩,?_⟩,
    fun z hz => (view z hz).1⟩
  intro floor k
  obtain ⟨A,d,G,Z,go,high,chain,seen⟩ := real i floor k
  have keep : (lock N m (a+i) v).holds A D d G := by
    apply (lock_iff go).mpr
    intro z ok
    exact ⟨fun pos => (seen z ok).1.mp ((view z ok).1.mpr pos),
      fun miss => (seen z ok).2.mp (mt (view z ok).1.mp miss)⟩
  obtain ⟨W,first,_⟩ := chain.split_at (show blocks A.h k ≤ blocks A.h (k+1) from
    mul_le_mul_of_nonneg_left (lt_add_one k).le zero_le)
  exact ⟨A,D,d,G,W,⟨go.rel,go.baseCol,go.bank,go.av,go.ledger,go.below,go.names,
    go.seen.1,go.seen.2,keep⟩,high,first⟩

theorem Realized.separates (real : Realized R ar N D C P)
    (tc : Test R ar N D C) (root : Rooted C) (size : Enough D N)
    (room : probesFit N) (sat : Compositional N P)
    (hu : IsSemiformula ℒₛₑₜ 1 u) (bd : existsCode u+1 ≤ N) (x I : V) :
    ∀ l, ∃ y ≥ l, SubsetAt P u x I y := by
  let i := I+1+(x+1)
  have hx : x < a+i := (lt_add_one x).trans_le (le_add_self.trans le_add_self)
  have lo : Below (a+i) I := fun k =>
    ((get_le I k).trans_lt (lt_add_one I)).trans_le (le_self_add.trans le_add_self)
  obtain ⟨v,act,agree⟩ := real.active tc size i
  have hit := act.forces_separation root room hx lo hu bd
  have fit : fitsAt N (existsCode u) 1 := ⟨bd,exists_form hu⟩
  have yes := (agree _ (fit.legal (lo.cons hx))).mpr hit
  have sf := check_form hu
  have al : IsSemiformula ℒₛₑₜ (1+1) (qqAll (checkCode u)) := by simpa using sf
  have op : Quant 0 (existsCode u) (qqAll (checkCode u)) := .inl ⟨rfl,rfl⟩
  intro l
  obtain ⟨y,high,ok⟩ := sat.cofinal _ _ _ _ _ op fit al (iff_of_true yes rfl) l
  have every := (sat.quantifiers.all _ _ _ (bindBudget bd op.lt) sf).mp (ok.mpr rfl)
  exact ⟨y,high,fun j => (sat.check_iff hu (check_bound bd) j y x I).mp (every j)⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
