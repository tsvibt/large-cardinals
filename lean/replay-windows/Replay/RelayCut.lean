module
public import Replay.RelayRecurrent
public import Replay.RelayFair
public import Replay.RelayCompress
public import Replay.HostDomination

@[expose] public section

/-! Direct nonstandard feedback argument. Query a first board to
obtain a bound for views, then tabulate the desired causal board.
Extract a cut from the second play. No internal strategy transformer
from feedback to registration is assumed. -/
set_option autoImplicit false
namespace Replay.Host.Relay
open Product.Family Logic Lower
variable {X : Type} [LinearOrder X] [Countable X] {R : Probe X} {B : Binary R}
  {K N : X} {d : ℕ}

omit [Countable X] in
/-- L and J can come from one certificate, H from another.
The three forward closure conditions are independent. -/
theorem mix {U W : Uniform.Spec X} (hu : Uniform.closed B U) (hw : Uniform.closed B W)
    (n : W.N = U.N) (d : W.D = U.D) : Uniform.closed B {U with H := W.H} := by
  obtain ⟨u,c,k,l,j,g⟩ := U
  obtain ⟨w,a,b,m,r,q⟩ := W
  change w = u at n
  change b = k at d
  subst w b
  exact ⟨hu.1,hu.2.1,hw.2.2.1,fun i Z x h =>
    ⟨(hu.2.2.2 i Z x h).1,(hu.2.2.2 i Z x h).2.1,(hw.2.2.2 i Z x h).2.2⟩⟩

theorem realize_at {depth : X} (h : R.Laws) (ind : Arith.Scheme B)
    (le : Format.num R d ≤ depth) (hw : Full.win B depth K N) (D : Label B d) :
    ∃ L : Launch X X X, Realizes D N L ∧ Ready L R N K ∧
      ∀ u v, (∀ j, j < N → R.digit u j = R.digit v j) → L u = L v := by
  obtain ⟨_,_,_,H,_,h₀⟩ := hw R.ops.base
  obtain ⟨G,f,read,real,agree⟩ := tabulate h ind.induction D N H
  obtain ⟨c,l,j,g,V,hv⟩ := hw G
  exact ⟨_,real,project_ready h ind le (mix hv.1 h₀.1 rfl rfl) hv read,
    fun u v e => congrArg (B.launch ind.induction h N d) (agree u v e)⟩

/-- Every standard number of columns can be read at the same
nonstandard depth. The chosen board may depend on the visible depth. -/
theorem realize (h : R.Laws) (ind : Arith.Scheme B)
    (big : h.fuel.Large K) (hw : Full.win B K K N) (D : Label B d) :
    ∃ L : Launch X X X, Realizes D N L ∧ Ready L R N K ∧
      ∀ u v, (∀ j, j < N → R.digit u j = R.digit v j) → L u = L v :=
  realize_at h ind (by rw [Uniform.num_eq h]; exact (big d).le) hw D

/-- Inspecting the first window already forces strict room above K. -/
theorem room (h : R.Laws) (ind : Arith.Scheme B)
    (big : h.fuel.Large K) (hw : Full.win B K K N) : K < N := by
  let _ : Nonempty X := ⟨R.ops.base⟩
  obtain ⟨L,_,⟨win,u,a,hw'⟩,_⟩ := realize h ind big hw (machine h (programLabel B h 0))
  obtain ⟨l,rfl,_⟩ := big.spend
  obtain ⟨_,_,_,_,_,hb,_⟩ := ((u l _ hw').1 (L R.ops.base a) rfl R.ops.base).finish
  exact hb.1.trans_le hb.2.1

/-- The visible depth may be any standard d through the physical
depth, even if the latter differs from the budget. -/
theorem cuts_at {depth : X} (h : R.Laws) (ind : Arith.Scheme B)
    (big : h.fuel.Large K) (hw : Full.win B depth K N) (le : Format.num R d ≤ depth)
    (room : K < N) :
    ∃ (I : X → Prop) (C : R.Cut I), I K ∧ (∀ j, I j → j < N) ∧
      ∀ p, TheoryAt d p → ∀ ns ss, C.model.eval p ns ss := by
  have hn : R.ops.next R.ops.base < N := (big 1).trans room
  obtain ⟨L,real,ready,agree⟩ := realize_at h ind le hw (machine h (programLabel B h d))
  obtain ⟨I,hk,below,down,more,exp,det⟩ :=
    common_cut h ind big (control h ind hn real agree) ready
  let C : R.Cut I := ⟨h,down _ _ hk (h.basic.least _),down,more,exp⟩
  have hh := determined C h ind below hn real det
  exact ⟨I,C,hk,below,C.validates ind.induction below
    (B.matrix_table ind.induction h (B.pairing ind.induction h) N d) hh⟩

theorem cuts (h : R.Laws) (ind : Arith.Scheme B)
    (big : h.fuel.Large K) (hw : Full.win B K K N) (d : ℕ) :
    ∃ (I : X → Prop) (C : R.Cut I), I K ∧ (∀ j, I j → j < N) ∧
      ∀ p, TheoryAt d p → ∀ ns ss, C.model.eval p ns ss :=
  cuts_at h ind big hw (by rw [Uniform.num_eq h]; exact (big d).le) (room h ind big hw)

/-- A single witness satisfies every standard tower bound,
even for an input from the nonstandard part of the original host. -/
theorem all_bounds (h : R.Laws) (ind : Arith.Scheme B)
    (big : h.fuel.Large K) (hw : Full.win B K K N)
    (φ : ArForm) (hp : Two.Provable Theory φ.piTwo)
    (r : ℕ) (a : X) (ha : a ≤ tower R r K) :
    ∃ b, (∀ s : ℕ, tower R s b < N) ∧ φ.sat R.ops [b,a] := by
  obtain ⟨d,hd⟩ := proof_depth hp
  obtain ⟨I,C,hk,below,hm⟩ := cuts h ind big hw d
  obtain ⟨b,hb⟩ := C.model.transfer C.inclusion φ hd hm a ⟨_,C.tower_mem hk r⟩ ha
  exact ⟨b.val,fun s => below _ (C.tower_mem b.property s),hb⟩

end Replay.Host.Relay
