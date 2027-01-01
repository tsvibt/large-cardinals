module
public import Replay.HostPayoff
public import Replay.HostSoundness

@[expose] public section

/-! Comprehension and induction on the actual initial segment of the host.
Only arithmetical word computations use host induction. -/
set_option autoImplicit false
namespace Replay.Host.Probe.Cut
open Lower Logic Product.Family
variable {X P : Type} [LinearOrder X] {R : Probe X} {d : ℕ} {I : X → Prop}
  {B : Binary R} {N : X} {L : Launch P X X} (C : R.Cut I)

theorem total (ind : B.Induction) (hn : ∀ j, I j → j < N)
    {c : R.Domain I} {b : Bool} (hb : C.model.mem c C.model.ops.base = b)
    (x : R.Domain I) : ∃ y, C.model.Reads b c x y := by
  obtain ⟨a,rfl⟩ := C.onto c
  obtain ⟨w,rfl⟩ := C.onto x
  obtain ⟨v,hv⟩ := Binary.answer ind C.laws b a w N
  exact ⟨R.trace I v,(C.reads_iff B _ a w _).mpr ⟨hb,fun j => hv _ (hn _ j.property)⟩⟩

def Announcement (ψ : Subtype I → Prop) (x y : R.Domain I) : Prop :=
  (∃ j, C.model.mem y j = true) →
    (C.model.mem x (C.model.ops.next (C.decode y)) = true ↔ ψ (C.decode y))

theorem cannot_win (ind : B.Induction) (hn : ∀ j, I j → j < N)
    (ψ : Subtype I → Prop) (c : R.Domain I) :
    ¬ C.model.TapeWins (C.Announcement ψ) false c := by
  intro hw
  have loses (x y) (h : C.model.Reads false c x y) : ¬ C.Announcement ψ x y :=
    fun e => absurd ((hw.2 x y h).mp e) (by decide)
  obtain ⟨y,hy⟩ := C.total ind hn hw.1 C.model.empty
  have fail := loses _ y hy
  have h0 (i) : C.model.mem C.model.empty i = false := B.zero i.val
  by_cases he : ∃ j, C.model.mem y j = true
  · let j := C.decode y
    have pos : ψ j := by
      by_contra hp
      exact fail fun _ => iff_of_false (by rw [h0]; decide) hp
    let x := R.trace I (R.exp (R.ops.next j.val))
    obtain ⟨v,hv⟩ := C.total ind hn hw.1 x
    have agree (l : Subtype I) (hl : l ≤ j) : C.model.mem y l = C.model.mem v l := by
      apply C.reads_causal B hy hv
      intro t ht
      rw [h0]
      symm
      apply Bool.eq_false_iff.mpr
      intro e
      have hle : t.val ≤ l.val := (Binary.below_next C.laws).mp ht
      exact (ne_of_lt (lt_of_le_of_lt (le_trans hle hl) (Binary.current C.laws j.val)))
        ((B.single _ _).mp e)
    have least := Binary.first_one ind C.laws
    obtain ⟨hit,prev⟩ := C.first_decode B least he
    have ev : C.decode v = j := C.decode_first B least
      ((agree j le_rfl).symm.trans hit) (fun i hi => (agree i hi.le).symm.trans (prev _ hi))
    apply loses x v hv
    intro _
    rw [ev]
    exact iff_of_true ((B.single _ _).mpr rfl) pos
  · exact fail fun h => (he h).elim


theorem comprehend (ind : B.Induction) (hn : ∀ j, I j → j < N)
    (tables : B.HasTests L N d) (det : DeterminedOn L R.digit I)
    (ψ : Subtype I → Prop) (hp : C.Compiled d (C.Announcement ψ)) :
    ∃ w : R.Domain I, ∀ j, C.model.mem w j = true ↔ ψ j := by
  obtain ⟨b,c,hc⟩ := C.winner ind hn tables det hp
  cases b with
  | false => exact (C.cannot_win ind hn ψ c hc).elim
  | true =>
    obtain ⟨a,rfl⟩ := C.onto c
    obtain ⟨v,hv⟩ := Binary.diagonal ind C.laws a N
    refine ⟨R.trace I v,fun j => ?_⟩
    obtain ⟨y,hy⟩ := C.total ind hn hc.1 (R.trace I (R.exp j.val))
    have eq := ((C.reads_iff B _ _ _ _).mp hy).2 (C.model.ops.next j)
    have ans : C.Announcement ψ y (R.trace I (R.exp j.val)) := (hc.2 _ _ hy).mpr rfl
    have he := ans ⟨j,(B.single _ _).mpr rfl⟩
    rw [C.decode_ask B (Binary.first_one ind C.laws)] at he
    change R.digit v j.val = true ↔ ψ j
    rw [hv _ (hn _ j.property),← he]
    exact iff_of_eq (congrArg (· = true) eq.symm)

theorem set_induction (ind : B.Induction) (w : R.Domain I)
    (hz : C.model.mem w C.model.ops.base = true)
    (hs : ∀ j, C.model.mem w j = true → C.model.mem w (C.model.ops.next j) = true) :
    ∀ t, C.model.mem w t = true := by
  obtain ⟨u,rfl⟩ := C.onto w
  intro t
  by_contra he
  obtain ⟨l,hl,hh,hp⟩ := Binary.least_bit ind C.laws false u t.val (Bool.eq_false_iff.mpr he)
  let j : Subtype I := ⟨l,C.down _ _ t.property hl⟩
  have hj : C.model.mem (R.trace I u) j ≠ true := Bool.eq_false_iff.mp hh
  obtain ⟨k,hk⟩ := C.basic.pred j (fun e => hj (e.symm ▸ hz))
  have lt : k.val < l := by
    change k < j
    rw [← hk]
    exact (C.basic.next_le _ _).mp le_rfl
  apply hj
  rw [← hk]
  exact hs k (by change R.digit u k.val = true; simpa using hp k.val lt)


theorem validates (ind : B.Induction) (hn : ∀ j, I j → j < N)
    (tables : B.HasTests L N d) (det : DeterminedOn L R.digit I) :
    ∀ p, TheoryAt d p → ∀ ns ss, C.model.eval p ns ss := by
  apply C.model.valid C.basic
  intro f hd ns ss
  have least := Binary.first_one ind C.laws
  have onto := C.decode_onto B least
  have hz := C.decode_empty B least
  have hc := C.comprehend ind hn tables det (fun j => C.model.eval f (j :: ns) ss)
    (C.model.compile_announcement C.decode onto hz f hd ns ss)
  rw [Model.comp_eval,Model.induct_eval,Model.det_eval]
  refine ⟨hc,?_,?_⟩
  · obtain ⟨w,hw⟩ := hc
    intro h0 step t
    exact (hw t).mp (C.set_induction ind w ((hw _).mpr h0)
      (fun j hj => (hw _).mpr (step j ((hw _).mp hj))) t)
  · obtain ⟨b,c,hw⟩ := C.winner ind hn tables det
      (D := fun x y => C.model.eval f ns (x :: y :: ss))
      (C.model.compile_payoff C.decode onto hz f hd ns ss)
    exact ⟨b,⟨c,hw⟩,fun _ ⟨_,hw'⟩ => C.exclusive B N hn (Binary.duel ind C.laws N) hw' hw⟩

end Replay.Host.Probe.Cut

namespace Replay.Host
open Lower Product.Family Logic
variable {X P : Type} [LinearOrder X] [Countable X] [Countable P] [Nonempty P]
  {R : Probe X} {B : Binary R} {L : Launch P X X} {d : ℕ} {K N : X}

/-- A single nonstandard game constructs a cut through K in its own
host. The host may disagree with standard arithmetic. -/
theorem internal_model (h : R.Laws) (ind : B.Induction) (tables : B.HasTests L N d)
    (hw : InternalWin L R.digit R.exp N K) :
    ∃ (I : X → Prop) (C : R.Cut I), I K ∧ (∀ j, I j → j < N) ∧
      ∀ p, TheoryAt d p → ∀ ns ss, C.model.eval p ns ss := by
  let _ : Nonempty X := ⟨K⟩
  obtain ⟨I,hk,hn,hd,hm,he,det⟩ := hw.common_cut h.mono
  let C : R.Cut I := ⟨h,hd _ _ hk (h.basic.least K),hd,hm,he⟩
  exact ⟨I,C,hk,hn,C.validates ind hn tables det⟩

theorem internal_transfer (h : R.Laws) (ind : B.Induction) (tables : B.HasTests L N d)
    (hw : InternalWin L R.digit R.exp N K)
    (φ : ArForm) (hp : Two.Provable (TheoryAt d) φ.piTwo) (a : X) (ha : a ≤ K) :
    ∃ b < N, φ.sat R.ops [b,a] := by
  obtain ⟨I,C,hk,hn,hm⟩ := internal_model h ind tables hw
  obtain ⟨b,hb⟩ := C.model.transfer C.inclusion φ hp hm a ⟨K,hk⟩ ha
  exact ⟨b.val,hn _ b.property,hb⟩

end Replay.Host
