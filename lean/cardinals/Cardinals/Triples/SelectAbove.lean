module

public import Cardinals.Triples.SelectCollection

/-!
# Old rows containing any given old name and all the numerals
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

variable {P : V → Prop}

/-- At the innermost test the slots are y, t, the marker and x.
The tag reads only y and its existentially bound successor. -/
def tagLimit : V := qqOr (neg ℒₛₑₜ hopCode) (underAt 0 1)
def aboveBody : V := qqAnd (qqAnd (underAt 0 1) (underAt 2 0)) (qqAll tagLimit)
def aboveCode : V := qqExs aboveBody

theorem tag_sf : IsSemiformula ℒₛₑₜ (1+1+1+1 : V) hopCode := by
  exact raiseForm hop_code_form (by rw [zero_add]; exact le_self_add.trans le_self_add)

theorem tag_limit_form : IsSemiformula ℒₛₑₜ (1+1+1+1 : V) tagLimit :=
  IsSemiformula.or.mpr ⟨tag_sf.neg,under_form lt4slot (Syntax.lt1.trans lt24slot)⟩

theorem above_body_form : IsSemiformula ℒₛₑₜ (1+1+1 : V) aboveBody := by
  have h1 := (lt_add_one (1 : V)).trans (lt_add_one _)
  have h0 := _root_.zero_lt_one.trans h1
  have h2 : (2 : V) < 1+1+1 := by rw [show (1+1 : V) = 2 by norm_num]; exact lt_add_one _
  refine IsSemiformula.and.mpr ⟨IsSemiformula.and.mpr ⟨under_form h0 h1,under_form h2 h0⟩,?_⟩
  simpa using tag_limit_form (V := V)

theorem Compositional.tag_at (sat : Compositional N P) (bd : hopCode+(1+1+1+1) ≤ N)
    (I y : V) :
    P ⟪hopCode,1+1+1+1,prepend y I⟫ ↔ Tagged P y := by
  have sf : IsSemiformula ℒₛₑₜ (1+1+1+1+1 : V) hopProbe := by
    simpa [hopCode] using tag_sf (V := V)
  refine (sat.quantifiers.exs _ _ _ bd sf).trans (exists_congr fun j => ?_)
  have h : hopProbe+(1+1+1+1+1) ≤ N := bindBudget bd (by simp [hopCode])
  have law := sat.hop_iff (u := ?[qqBvar 0,qqBvar 1]) (v := ?[qqBvar 1,qqBvar 0]) h (by simp) (by simp)
    (prepend j (prepend y I))
  simpa only [hopProbe,Hop,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero,addrVal,bound_position,hd_addr,addr1] using law

def AboveBudget (N : V) := aboveCode+(1+1) ≤ N ∧ hopCode+(1+1+1+1) ≤ N

theorem Compositional.above_iff (sat : Compositional N P) (bd : AboveBudget N) (x a : V) :
    P ⟪aboveCode,1+1,prepend a (prepend x 0)⟫ ↔
      ∃ t, (interp P 0 t a ∧ interp P 0 x t) ∧ ∀ y, Tagged P y → interp P 0 y t := by
  have h1 := (lt_add_one (1 : V)).trans (lt_add_one _)
  have h0 := _root_.zero_lt_one.trans h1
  have h2 : (2 : V) < 1+1+1 := by rw [show (1+1 : V) = 2 by norm_num]; exact lt_add_one _
  have h := IsSemiformula.and.mpr ⟨under_form h0 h1,under_form h2 h0⟩
  have all : IsSemiformula ℒₛₑₜ (1+1+1 : V) (qqAll tagLimit) := by
    simpa using tag_limit_form (V := V)
  have b : aboveBody+(1+1+1) ≤ N := bindBudget bd.1 (by simp [aboveCode])
  have l : qqAnd (underAt 0 1) (underAt 2 0)+(1+1+1) ≤ N := subBudget b (by simp [aboveBody])
  have r : qqAll tagLimit+(1+1+1) ≤ N := subBudget b (by simp [aboveBody])
  have e : tagLimit+(1+1+1+1) ≤ N := bindBudget r (by simp)
  refine (sat.quantifiers.exs _ _ _ bd.1 above_body_form).trans (exists_congr fun t => ?_)
  unfold aboveBody at b ⊢
  rw [sat.booleans.conj _ _ _ _ b h all,sat.booleans.conj _ _ _ _ l (under_form h0 h1) (under_form h2 h0),
    sat.under h0 h1 (subBudget l (by simp)),sat.under h2 h0 (subBudget l (by simp)),hd_addr,
    addr1,addr2,sat.quantifiers.all _ _ _ r tag_limit_form]
  refine and_congr Iff.rfl (forall_congr' fun y => ?_)
  have h1' := Syntax.lt1.trans (lt24slot (V := V))
  unfold tagLimit at e ⊢
  rw [sat.booleans.disj _ _ _ _ e tag_sf.neg (under_form lt4slot h1'),
    sat.dual tag_sf bd.2 (subBudget e (by simp)),sat.tag_at bd.2,
    sat.under lt4slot h1' (subBudget e (by simp)),hd_addr,addr1,imp_iff_not_or]

def OldRows (P : V → Prop) (a : V) := ∀ x, interp P 0 x a →
  ∃ r, interp P 0 r a ∧ interp P 1 x r ∧ ∀ y, Tagged P y → interp P 1 y r

namespace Profile

theorem WireData.tags_old (data : WireData P N s) (y : V) (h : Tagged P y) : interp P 0 y (s+1) := by
  obtain ⟨x,hop⟩ := h
  obtain ⟨_,D,_,real⟩ := data.selected
  let l := x+1+(y+1)
  let r := s+1+1+1+l
  have hx : x < r := (lt_add_one _).trans_le (le_self_add.trans le_add_self)
  have hy : y < r := (lt_add_one _).trans_le (le_add_self.trans le_add_self)
  have ha : s+1 < r := ((lt_add_one _).trans (lt_add_one _)).trans_le le_self_add
  obtain ⟨M,b,F₀,W,run,_,_,eq⟩ := real l 0 0
  have view : Seen P N r D b F₀ := eq
  obtain ⟨_,_,num⟩ := view.hop_read run data.room hx hy hop
  obtain ⟨_,⟨S,O,U,p,f,L,ea,ed⟩,_⟩ := run.seen.2
  rw [view.inside run Wire.has_forward data.room hy ha,ea]
  exact Window.below_base M L.av L.small num.1 num.2.2.1

theorem WireData.old_rows (data : WireData P N s) (sat : Compositional N P)
    (bd : AboveBudget N) (rows : RangeRows P (s+1)) : OldRows P (s+1) := by
  intro x hx
  have empty : OldArgs P (s+1) 0 := by
    intro j
    rw [zget_far zero_le]
    exact data.regions.numbers 0 zero_le
  have fit : fitsAt N aboveCode (1+1) := ⟨bd.1,by simpa [aboveCode] using above_body_form (V := V)⟩
  have act := data.agreement _ _ _ fit (empty.cons hx)
  rw [sat.above_iff bd,sat.above_iff bd] at act
  obtain ⟨t,⟨ht,hit⟩,all⟩ := act.mpr ⟨_,⟨data.regions.between,hx⟩,data.tags_old⟩
  obtain ⟨r,hr,mem⟩ := rows t ht
  exact ⟨r,hr,mem _ hit,fun y h => mem _ (all y h)⟩
end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
