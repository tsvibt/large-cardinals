module

public import Cardinals.Triples.WireBits

/-!
# Reversing the guarded successor test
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
    {ar : ℒₒᵣ-relation[V] Wire.rel}

def prevProbe : V := hopBody ?[qqBvar 1,qqBvar 0] ?[qqBvar 0,qqBvar 1]
def prevCode : V := qqExs prevProbe
def HasPrev (P : V → Prop) (x : V) := ∃ y, Hop P x y

theorem prev_body : IsSemiformula ℒₛₑₜ (0+1+1+1 : V) prevProbe :=
  hop_form (by simp) (by simp)

theorem prev_form : IsSemiformula ℒₛₑₜ (0+1+1 : V) prevCode := by
  simpa [prevCode] using (prev_body (V := V))

theorem Compositional.prev_meaning (sat : Compositional N P) (bd : prevCode+(0+1+1) ≤ N) (x : V) :
    evaluate P prevCode 0 0 x ↔ HasPrev P x := by
  refine (sat.quantifiers.exs _ _ _ bd prev_body).trans (exists_congr fun j => ?_)
  have h : prevProbe+(0+1+1+1) ≤ N := bindBudget bd (by simp [prevCode])
  have law := sat.hop_iff (u := ?[qqBvar 1,qqBvar 0]) (v := ?[qqBvar 0,qqBvar 1]) h (by simp) (by simp)
    (prepend j (prepend x (prepend 0 0)))
  simpa only [prevProbe,Hop,nth_adjoin_zero,nth_adjoin_one,addrVal,bound_position,hd_addr,addr1] using law

theorem Seen.prev_at (view : Seen P N s D b F₀)
    (run : Realizes Wire.rel N (restrict Wire.rel ar N D C) A D b F₀)
    (path : Chain A.t A.h (blocks A.h (0+1)) F₀.col W)
    (bd : prevCode+(0+1+1) ≤ N) (hx : x < s)
    (old : A.Number F₀.col (k+1) (zget F₀.names x)) (new : A.Number F₀.col k u) :
    evaluate P prevCode 0 0 x := by
  have op : Quant 0 prevCode (prevProbe : V) := .inl ⟨rfl,rfl⟩
  have fit : fitsAt N prevCode (0+1+1) := ⟨bd,prev_form⟩
  have pos := zero_le.trans_lt hx
  have lo := ((zero_below pos).cons pos).cons hx
  obtain ⟨q,ok,read⟩ := Aligned.make D (0+1+1) lo run.names
  have body := fit.body op.lt prev_body
  have valid : Accepts A.L (width D (0+1+1+1)) (point A.t F₀.col 0) ⟪q,u⟫ := by
    rw [width_next,accepts_next,pi₁_pair,pi₂_pair]
    exact ⟨ok.1,new.1⟩
  have index : 0 < width D (0+1+1) := by
    unfold width
    exact (zero_le.trans_lt (lt_add_one _)).trans_le le_self_add
  have child : bitAt b (slot 0) ⟪prevProbe,0+1+1+1,F₀.col,⟪q,u⟫⟫ := by
    have one : item ⟪q,u⟫ 1 = item q 0 := by simpa using item_shift ⟪q,u⟫ 0
    refine hop_hit (u := ?[qqBvar 1,qqBvar 0]) (v := ?[qqBvar 0,qqBvar 1]) run body (by simp) (by simp) valid new old ?_ ?_ <;>
      rw [argsAt,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero,bound_position,bound_position,
        one,item_zero ⟪q,u⟫,pi₂_pair,read.2 0 index,hd_addr]
  have no := instance_clash run op fit prev_body path (height_blocks A.h 0) ok
    ⟨new.1,new.2.1⟩ child
  have yes : Chosen P 0 prevCode (0+1+1) (prepend x (prepend 0 0)) :=
    Classical.byContradiction fun fail =>
      no ((agreed_bit fit lo read (opposite 0) view).mp (not_chosen.mpr fail))
  exact yes.mpr rfl

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
