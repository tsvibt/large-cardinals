module

public import Cardinals.Triples.PowerNumber

/-!
# A usable bottom successor forces the existential sign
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
variable {A : Trial V} {F₀ : Page V} {P : V → Prop} {C : Condition V m s}
    {ar : ℒₒᵣ-relation[V] nextRel}

def nextCode : V := qqExs (probe 0)
def Numerical (P : V → Prop) (x : V) := ∃ y, interp P 0 y x

theorem next_body : IsSemiformula ℒₛₑₜ (0+1+1+1 : V) (probe 0) := by
  simp [probe,binary_rel (V := V) (r := 0) (.inl rfl)]

theorem next_form : IsSemiformula ℒₛₑₜ (0+1+1 : V) nextCode := by
  simpa [nextCode] using (next_body (V := V))

theorem Compositional.next_iff (sat : Compositional N P) (bd : nextCode+(0+1+1) ≤ N) (x : V) :
    evaluate P nextCode 0 0 x ↔ Numerical P x := by
  refine (sat.quantifiers.exs _ _ _ bd next_body).trans (exists_congr fun j => ?_)
  have hv : IsSemitermVec ℒₛₑₜ (2 : V) (0+1+1+1) ?[qqBvar 0,qqBvar 1] := by simp
  have law := sat.atoms.rel _ _ _ _ (prepend j (prepend x (prepend 0 0)))
    (binary_rel (.inl rfl)) hv (bindBudget bd (by simp [nextCode,probe]))
  simpa only [probe,nth_adjoin_zero,nth_adjoin_one,addrVal,bound_position,hd_addr,addr1] using law

theorem Seen.next_at (view : Seen P N s D b F₀)
    (run : Realizes nextRel N (restrict nextRel ar N D C) A D b F₀)
    (path : Chain A.t A.h (blocks A.h (0+1)) F₀.col W)
    (bd : nextCode+(0+1+1) ≤ N) (hx : x < s)
    (old : A.Number F₀.col k (zget F₀.names x)) (new : A.Number F₀.col (k+1) u) :
    evaluate P nextCode 0 0 x := by
  have op : Quant 0 nextCode (probe (0 : V)) := .inl ⟨rfl,rfl⟩
  have fit : fitsAt N nextCode (0+1+1) := ⟨bd,next_form⟩
  have pos := zero_le.trans_lt hx
  have lo := ((zero_below pos).cons pos).cons hx
  obtain ⟨q,ok,read⟩ := Aligned.make D (0+1+1) lo run.names
  have body := fit.body op.lt next_body
  obtain ⟨fitB,high,_⟩ := limits run body
  have hv : IsSemitermVec ℒₛₑₜ (2 : V) (0+1+1+1) ?[qqBvar 0,qqBvar 1] := by simp
  have valid : Accepts A.L (width D (0+1+1+1)) (point A.t F₀.col 0) ⟪q,u⟫ := by
    rw [width_next,accepts_next,pi₁_pair,pi₂_pair]
    exact ⟨ok.1,new.1⟩
  have law := (run.bank.1.2.2.2.2.2.1 _ _ _ _ (binary_rel (.inl rfl)) hv).1 fitB
    F₀.col ⟪q,u⟫ (run.av.edge.target.truncate high.le) valid
  have index : 0 < width D (0+1+1) := by
    unfold width
    exact (zero_le.trans_lt (lt_add_one _)).trans_le le_self_add
  have arg : argsAt (0+1+1+1) ?[qqBvar 0,qqBvar 1] ⟪q,u⟫ = ⟪u,zget F₀.names x⟫ := by
    have one : item ⟪q,u⟫ 1 = item q 0 := by simpa using item_shift ⟪q,u⟫ 0
    rw [argsAt,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero,bound_position,bound_position,
      one,item_zero,pi₂_pair,read.2 0 index,hd_addr]
  rw [arg] at law
  have child : bitAt b (slot 0) ⟪probe 0,0+1+1+1,F₀.col,⟪q,u⟫⟫ := by
    rw [show slot (0 : V) = 11 by simp [slot]]
    apply law.1.mpr
    have yes := (first_numbers A new old).mpr (by rw [run.rel]; rfl)
    simpa [dispatch,Tuples.side] using yes
  have no := instance_clash run op fit next_body path (height_blocks A.h 0) ok
    ⟨new.1,new.2.1⟩ child
  have yes : Chosen P 0 nextCode (0+1+1) (prepend x (prepend 0 0)) :=
    Classical.byContradiction fun fail =>
      no ((agreed_bit fit lo read (opposite 0) view).mp (not_chosen.mpr fail))
  exact yes.mpr rfl

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
