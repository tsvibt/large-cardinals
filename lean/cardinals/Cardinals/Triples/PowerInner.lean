module

public import Cardinals.Triples.PowerCopies

/-!
# Transfer an intersection witness for a single arbitrary later parameter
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

theorem Active.forces_copy {t : V} (act : Active R ar N D C v) (root : Rooted C)
    (collector : CollectorAt C y) (space : SpaceFor R N C x y) (room : probesFit N)
    (hx : x < a) (hy : y < a) (ht : t < a) (bd : copyCode+(1+1+1) ≤ N)
    (top : qqVerum+(0+1+1) ≤ N) :
    Tokens.sat N a v ⟪⟪copyCode,1+1+1,copyArgs x y t⟫,0⟫ := by
  have cost := meet_bound (test_bound bd)
  obtain ⟨w,same,next⟩ := act.insert_inside space ⟨cost,meet_sf⟩ (meetArgs hx hy ht) hx hy
  obtain ⟨P,real,sat,agree⟩ := next.complete_model (zero_le.trans_lt (lt_add_one a)) room
  have root' : Rooted (C.both (lock N m a v)) := fun M d b F₀ h => root M d b F₀ h.1
  have col' : CollectorAt (C.both (lock N m a v)) y :=
    fun M d b F₀ h => collector M d b F₀ h.1
  have part := real.intersection hx hy ht root' room sat cost
  have hit := real.in_collector hx hy ht root' col' room sat top
  have holds := (sat.copy_iff bd x y t).mpr ⟨a,hit,part⟩
  have fit : fitsAt N copyCode (1+1+1) := ⟨bd,copy_sf⟩
  have lo := copy_below hx hy ht
  have ok := fit.legal lo
  have ok' := fit.legal (lo.enlarge (lt_add_one a).le)
  exact (same _ ok).1.mpr ((same_sat ok ok' w 0).mpr ((agree _ ok').mp holds))

theorem Realized.tower_collect (pos : 0 < a) (real : Realized R ar N D (tower C pos) P)
    (tc : Test R ar N D C) (root : Rooted C) (size : Enough D N)
    (room : probesFit N) (sat : Compositional N P) (hx : x < a)
    (bd : copyCode+(1+1+1) ≤ N) (top : qqVerum+(0+1+1) ≤ N) :
    Collect P x (a+1+1) := by
  intro t
  let r := a+1+1+1+(t+1)
  have ht : t < r := (lt_add_one t).trans_le le_add_self
  have hy : a+1+1 < r := (lt_add_one _).trans_le le_self_add
  have hx' := ((hx.trans (lt_add_one a)).trans (lt_add_one _)).trans hy
  obtain ⟨v,act,agree⟩ := real.active (towerTest tc pos) size (t+1)
  have hit := act.forces_copy (tower_root root pos) (tower_at C pos le_self_add)
    (tower_space C pos hx le_self_add) room hx' hy ht bd top
  have fit : fitsAt N copyCode (1+1+1) := ⟨bd,copy_sf⟩
  exact (sat.copy_iff bd x _ t).mp ((agree _ (fit.legal (copy_below hx' hy ht))).mpr hit)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
