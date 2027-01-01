module

public import Cardinals.Triples.PriorInduction

/-!
# Read the actual binder guard from the packed table
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)} {R : Comparison L}

variable {E : RankTest L r} {le : r ≤ h} {F G : Signs (L.prod L) (1+1)}

theorem packed_growth (small : r ≤ 1+1+1+1+1+1) (size : Enough D N)
    (start : Column t H B) (hb : (point t B H).val = base w)
    (f : Safe (twoQualified E le) F (0+1)) (g : Safe (twoQualified E le) G (0+1))
    (fr : ∀ n ≤ N, Frame (domain L (width D n)) (frameAt T D n)) (extraL : Frame L d)
    (packed : Packed b N h (share (fields E (answers F G) D h T d)))
    (hw : world (compile b) = w) (he : Syntax.height b = h)
    (up : F.Increasing (pairs R)) (down : G.Increasing (pairs R))
    (self : ∀ x a, R.rel x a a) (ar : ℒₒᵣ-relation₃ R.rel)
    (fit : Fit b c n) (sf : IsSemiformula ℒₛₑₜ n c) :
    Grows L R D b 11 12 c n := by
  have litLaw := literals size f g fr packed hw
  subst w
  subst h
  have ins := (assemble small size start hb f g fr extraL).inputs packed (compiled b)
  suffices A : Kit b D E le F G R from A.induction ar fit sf
  have enough' : Enough D (limit b) := by rw [packed.1]; exact size
  refine ⟨ins,enough',litLaw,up,down,self,?_,?_,small⟩
  · intro m hm
    unfold extra
    rw [packed.field (((lt1.trans lt2).trans lt3).trans lt4).le (hm.trans packed.1.le)]
    norm_num [share,mux]
    rw [field_extra]
    exact extraL
  intro u m du room lo
  have short := room.trans packed.1.le
  rw [packed.guard (du.depth.trans packed.1.le) (du.code.trans packed.1.le)]
  norm_num [share,mux]
  rw [field_guard]
  have fp := fr (m+1) short
  rw [width_next,domain_next] at fp
  have high := ((lt_add_one (allow b u)).le.trans (lt_add_one _).le).trans
    (ins.room.high du.code).le
  exact uniform (guardTest_def E) (fresh (domain L (width D m)) E) fp
    (fun _ _ => Iff.rfl) _ high lo

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
