module
public import Replay.RelayProjection
public import Replay.DiagonalSuffix

@[expose] public section

/-! Compress a feedback board to any visible depth d below the
host depth. The suffix may be nonstandard. A second closed view table
bounds its addresses independently of the board and its section codes. -/
set_option autoImplicit false
namespace Replay.Host.Relay
open Uniform
variable {X : Type} [LinearOrder X] [Countable X] {R : Probe X} {B : Binary R}
  {K G V H : X} {U : Spec X} {d : ℕ} {f : X → X}

/-- The output read by the projected ticket is also a possible output
of the physical section. The feedback condition then gives a new
section at exactly this word. -/
theorem project_ready (h : R.Laws) (ind : Arith.Scheme B) (hd : Format.num R d ≤ U.D)
    (hc₀ : closed B {U with H := H}) (hv : Full.valid B U G K V)
    (padRead : Padded B U.N H d G f) :
    Ready (fun u => B.launch ind.induction h U.N d (f u)) R U.N K := by
  apply Projection.ready h ind.induction hd hv
  intro k s u p a w zs S hp hz ht
  obtain ⟨Z,T,views,ho,done⟩ := Diagonal.terminal_at (leaf := Full.finish B U G V k s p a w)
    h ind hv.1 hc₀ zs (by rw [hz]; exact hd) ht
  refine ⟨T,ho,fun v r out => done v r ⟨out.1,?_⟩⟩
  intro j hj
  obtain ⟨Y,hy,view⟩ := views j hj
  let b := R.digit a R.ops.base
  let xs := (if b then v else w) :: (if b then w else v) :: zs
  exact ⟨_,view,(out.2 j hj).trans (padRead u p hp j hj xs (by simp [xs,hz]) Y hy).symm⟩

end Replay.Host.Relay
