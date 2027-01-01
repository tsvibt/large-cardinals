module

public import Cardinals.Triples.PowerInner

/-!
# Decide existence of one collector before the subset is named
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

theorem stage_le (a : V) : a ≤ a+1+1+1 :=
  ((lt_add_one a).trans ((lt_add_one _).trans (lt_add_one _))).le

theorem Active.forces_collector (act : Active R ar N D C v) (root : Rooted C)
    (room : probesFit N) (hx : x < a) (bd : collectCode+1 ≤ N)
    (top : qqVerum+(0+1+1) ≤ N) :
    Tokens.sat N a v ⟪⟪collectCode,1,prepend x 0⟫,0⟫ := by
  have pos := zero_le.trans_lt hx
  obtain ⟨tc⟩ := act.2.1
  let tc' := tc.locked v
  obtain ⟨w,next⟩ := start_active (towerTest tc' pos) act.1 (tower_open act.2.2.2 pos top)
  have same : Complete N a v w := by
    obtain ⟨M,d,b,F₀,Y,rfl,run,_,path⟩ := next.2.2.1
    have old : Realizes R N C M d b F₀ :=
      ⟨run.rel,run.baseCol,run.bank,run.av,
        fun _ hi => run.ledger _ (hi.trans_le (stage_le m)),
        fun _ hi => run.below _ (hi.trans_le (stage_le m)),
        fun _ hi => run.names _ (hi.trans_le (stage_le a)),run.seen.2.1.1.1.1⟩
    exact exact_of_lock old run.seen.2.1.1.1.2 (k := 0) (by rw [zero_add]; exact path)
  obtain ⟨P,real,sat,agree⟩ := next.complete_model (pos.trans_le (stage_le a)) room
  have part := real.tower_collect pos tc' (fun M d b F₀ h => root M d b F₀ h.1)
    act.1 room sat hx (copy_bound bd) top
  have holds := (sat.collect_iff bd x).mpr ⟨a+1+1,part⟩
  have fit : fitsAt N collectCode 1 := ⟨bd,collect_sf⟩
  have lo := (zero_below pos).cons hx
  have ok := fit.legal lo
  have ok' := fit.legal (lo.enlarge (stage_le a))
  exact (same _ ok).1.mpr ((same_sat ok ok' w 0).mpr ((agree _ ok').mp holds))

theorem Realized.collectors (real : Realized R ar N D C P)
    (tc : Test R ar N D C) (root : Rooted C) (size : Enough D N)
    (room : probesFit N) (sat : Compositional N P)
    (bd : collectCode+1 ≤ N) (top : qqVerum+(0+1+1) ≤ N) : Collectors P := by
  intro x l
  have hx : x < a+(x+1) := (lt_add_one x).trans_le le_add_self
  obtain ⟨v,act,agree⟩ := real.active tc size (x+1)
  have hit := act.forces_collector root room hx bd top
  have fit : fitsAt N collectCode 1 := ⟨bd,collect_sf⟩
  have lo := (zero_below (zero_le.trans_lt hx)).cons hx
  have yes := (agree _ (fit.legal lo)).mpr hit
  have op : Quant 0 collectCode (qqAll copyCode : V) := .inl ⟨rfl,rfl⟩
  have sf : IsSemiformula ℒₛₑₜ (1+1 : V) (qqAll copyCode) := by simpa using (copy_sf (V := V))
  obtain ⟨z,large,ok⟩ := sat.cofinal _ _ _ _ _ op fit sf (iff_of_true yes rfl) l
  exact ⟨z,large,(sat.collect_body bd _ _).mp (ok.mpr rfl)⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
