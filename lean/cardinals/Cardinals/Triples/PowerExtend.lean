module

public import Cardinals.Triples.PowerTest
public import Cardinals.Triples.RawExtend

/-!
# Realize a new record below the same collector while preserving all old signs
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
variable {A : Trial V} {F₀ F₁ : Page V} {R : V → V → Prop} {ar : ℒₒᵣ-relation R}
    {C : Condition V m s} {args : Args V s n} {g : Word A}
def SpaceFor (R : V → V → Prop) (N : V) (C : Condition V m s) (x y : V) :=
  ∀ (A : Trial V) (d b : V) (F₀ : Page V) (Y : V),
    Realizes R N C A d b F₀ → Chain A.t A.h (blocks A.h (0+1)) F₀.col Y →
    Gap A F₀.col (zget F₀.names x) (zget F₀.names y)

theorem Active.insert_inside (act : Active R ar N D C v) (space : SpaceFor R N C x y)
    (ok : allowedCode N c n) (args : Args V s n) (hx : x < s) (hy : y < s) :
    ∃ w, Complete N s v w ∧
      Active R ar N D (inside (C.both (lock N m s v)) c args hx hy) w := by
  obtain ⟨tc⟩ := act.2.1
  have op : Open R N (restrict R ar N D (inside (C.both (lock N m s v)) c args hx hy)) := by
    intro h k
    obtain ⟨M,d,b,F₀,Y,run,high,path⟩ := act.2.2.2 h (k+1)
    obtain ⟨Z,front,_⟩ := path.split_at (show blocks M.h (0+1) ≤ blocks M.h (k+1) from
      mul_le_mul_of_nonneg_left (add_le_add zero_le le_rfl) zero_le)
    have base : Realizes R N C M d b F₀ :=
      ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,run.seen.2.1⟩
    obtain ⟨G,U,out,rest⟩ := place_inside run ok args hx hy (space M d b F₀ Z base front) path
    exact ⟨M,d,b,G,U,⟨out.rel,out.baseCol,out.bank,out.av,out.ledger,out.below,out.names,
      out.seen.1.1,out.seen.1.2,out.seen.2⟩,high,rest⟩
  obtain ⟨w,next⟩ := start_active ((tc.locked v).between c args hx hy) act.1 op
  refine ⟨w,?_,next⟩
  obtain ⟨M,d,b,F₀,Y,rfl,run,_,path⟩ := next.2.2.1
  have old : Realizes R N C M d b F₀ :=
    ⟨run.rel,run.baseCol,run.bank,run.av,
      fun _ hi => run.ledger _ (hi.trans (lt_add_one m)),
      fun _ hi => run.below _ (hi.trans (lt_add_one m)),
      fun _ hi => run.names _ (hi.trans (lt_add_one s)),run.seen.2.1.1⟩
  exact exact_of_lock old run.seen.2.1.2 (k := 0) (by rw [zero_add]; exact path)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
