module

public import Cardinals.Triples.WireNext

/-!
# Totality of the guarded successor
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

theorem Seen.wired_successor (view : Seen P N s D b F₀)
    (run : Realizes Wire.rel N (restrict Wire.rel ar N D C) A D b F₀)
    (path : Chain A.t A.h (blocks A.h (0+1+1)) F₀.col W)
    (bd : hopCode+(0+1+1) ≤ N) (hx : x < s)
    (num : A.Number F₀.col k (zget F₀.names x)) : evaluate P hopCode 0 0 x := by
  have len : blocks A.h (0+1)+1 ≤ blocks A.h (0+1+1) := by
    unfold blocks
    rw [mul_add _ (0+1) 1,mul_one]
    exact add_le_add le_rfl le_add_self
  obtain ⟨Z,front,_⟩ := path.split_at len
  obtain ⟨U,edge,tail⟩ := front.split
  obtain ⟨u,new⟩ := next_label run edge num
  let v := Tokens.frame D b F₀.col F₀.names
  have keep : (lock N m s v).holds A D b F₀ := by
    apply (lock_iff run).mpr
    exact fun z ok => ⟨id,fun no => (view z ok).2.mp (mt (view z ok).1.mp no)⟩
  let Q := restrict Wire.rel ar N D C
  have full : Realizes Wire.rel N (Q.both (lock N m s v)) A D b F₀ :=
    ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,run.seen,keep⟩
  obtain ⟨G,J,out,maps⟩ := full.advance edge
  let F₁ : Page V := ⟨U,F₀.codes,G,J⟩
  have out' : Realizes Wire.rel N Q A D b F₁ :=
    ⟨out.rel,out.baseCol,out.bank,out.av,out.ledger,out.below,out.names,out.seen.1⟩
  have exactSigns := exact_of_lock out' out.seen.2 (k := 0) tail
  have seen : Seen P N s D b F₁ := fun z ok =>
    ⟨(view z ok).1.trans (exactSigns z ok).1,(not_congr (view z ok).1).trans (exactSigns z ok).2⟩
  have old : A.Number U k (zget J x) := by
    rw [maps x hx]
    exact send_number A edge num
  exact seen.hop_at out' tail bd hx old new

theorem Realized.wired_serial (real : Realized Wire.rel ar N D C P)
    (sat : Compositional N P) (room : probesFit N) (bd : hopCode+(0+1+1) ≤ N)
    (h : Hop P x y) : Tagged P x := by
  let l := x+1+(y+1)
  have hx : x < s+l := (lt_add_one _).trans_le (le_self_add.trans le_add_self)
  have hy : y < s+l := (lt_add_one _).trans_le (le_add_self.trans le_add_self)
  obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real l 0 (0+1)
  have view : Seen P N (s+l) D b F₀ := eq
  obtain ⟨k,old,_⟩ := view.hop_read run room hx hy h
  exact (sat.hop_meaning bd x).mp (view.wired_successor run path bd hx old)

theorem Realized.wired_zero (real : Realized Wire.rel ar N D C P) (root : Rooted C)
    (sat : Compositional N P) (bd : hopCode+(0+1+1) ≤ N) : Tagged P 0 := by
  obtain ⟨M,b,F₀,W,run,_,path,eq⟩ := real (0+1) 0 (0+1)
  have view : Seen P N (s+(0+1)) D b F₀ := eq
  have hz := root M D b F₀ run.seen.2
  exact (sat.hop_meaning bd 0).mp (view.wired_successor run path bd
    ((lt_add_one 0).trans_le le_add_self) hz)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
