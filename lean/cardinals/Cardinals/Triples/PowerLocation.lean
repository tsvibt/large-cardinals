module

public import Cardinals.Triples.PowerEntry

/-!
# Position a durable record between an argument and its collector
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
theorem Gap.locate (gap : Gap A T x y) (bank : Ordered A N D b)
    (start : Column A.t A.H A.B) (av : Available A.t A.H A.h A.B T)
    (hx : usable A T x) (hy : usable A T y)
    (one : Edge A.t A.h T Y) (two : Edge A.t A.h Y S)
    (front : Chain A.t A.h (frontSize A.h) S U)
    (ok : allowedCode N c n) (input : readyAt A D T n q) :
    ∃ z, Kept A D b c n U (moveOld A D T U n q) z ∧
      ¬leq A.w (coord A.t U 0) (π₁ z) ∧
      under A.w (passLabel A T U x) z ∧ under A.w z (passLabel A T U y) := by
  obtain ⟨u,v,hu,hv,hup,hvp,xu,uv,vy⟩ := gap.room
  let B₀ : Labels (carrier A.w) := ⟨π₁ u,top_mem A hu.1⟩
  have large : A.t.table.lt (point A.t A.B A.H) B₀ := by
    intro bad
    apply hup
    rw [← A.hb]; exact (A.t.rep.le B₀ _).mpr bad
  obtain ⟨z,kept,cut,top,small⟩ := fixed_install A bank start av hv hvp B₀ large uv
    one two front ok input
  have step := (one.trans two).trans front.edge
  have hx' := send_usable A av step hx
  have hy' := send_usable A av step hy
  have hv' := send_usable A av step hv
  have bd := ((raw A).ordered.coherent A.t kept.2.1.1).1
  have bc := ((raw A).ordered.coherent A.t hy'.1).1
  refine ⟨z,kept,small,?_,?_⟩
  · intro bad
    have ux : leq A.w B₀ (π₁ x) :=
      (A.t.2.2.2 _ B₀.property _ bd _ (top_mem A hx.1)).2 cut.1
        ((A.t.2.2.2 _ bd _ (top_mem A hx'.1) _ (top_mem A hx.1)).2 bad (top_pass A hx.1 step).1)
    exact xu ((A.t.2.2.2 _ ((raw A).ordered.coherent A.t hu.1).1
      _ B₀.property _ (top_mem A hx.1)).2 ((raw A).upward A.t hu.1).1 ux)
  intro bad
  apply lower_pass A hy.1 hv.1 vy step
  exact (A.t.2.2.2 _ bc _ (top_mem A kept.2.1.1) _ (top_mem A hv'.1)).2 bad
    ((A.t.2.2.2 _ (top_mem A kept.2.1.1) _ (top_mem A hv.1) _ (top_mem A hv'.1)).2
      top.2 (top_pass A hv.1 step).2)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
