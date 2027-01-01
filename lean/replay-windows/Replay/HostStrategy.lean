module
public import Replay.HostRestriction
public import Replay.Peano

@[expose] public section

/-! Read a host's bit strategies on their traces. The address of an
arbitrary visible history in the cut is still a number of the cut.
Even if the cut is not well ordered, equality of histories entails
equality of addressed bits. -/
set_option autoImplicit false
namespace Replay.Host.Probe.Cut
variable {X : Type} [LinearOrder X] {R : Probe X} {I : X → Prop} (C : R.Cut I) (B : Binary R)

theorem address_iff (b : Bool) (w : X) (j r : Subtype I) :
    C.model.Addressed b (R.trace I w) j r ↔
      r.val = B.key w (if b then j.val else R.ops.next j.val) := by
  let k := if b then j else C.model.ops.next j
  have he : k.val = (if b then j.val else R.ops.next j.val) := by cases b <;> rfl
  rw [← he]
  change (R.exp k.val ≤ r.val ∧ r.val < R.exp (R.ops.next k.val) ∧
    ∀ t : Subtype I, t < k → R.digit r.val t.val = R.digit w t.val) ↔ _
  constructor
  · rintro ⟨hl,hu,hb⟩
    apply B.unique _ _ _ hl hu
    intro t ht
    exact hb ⟨t,C.down _ _ k.property ht.le⟩ ht
  · intro hr
    rw [hr]
    exact ⟨(B.range _ _).1,(B.range _ _).2,fun t ht => B.low w _ t.val ht⟩

include B in
theorem address_exists (b : Bool) (w : X) (j : Subtype I) :
    ∃ r, C.model.Addressed b (R.trace I w) j r := by
  let k := if b then j else C.model.ops.next j
  have hk := C.down _ _ (C.exp _ (C.next_mem k)) (B.range w k.val).2.le
  refine ⟨⟨_,hk⟩,(C.address_iff B b w j _).mpr ?_⟩
  cases b <;> rfl

theorem reads_iff (b : Bool) (a w : X) (y : R.Domain I) :
    C.model.Reads b (R.trace I a) (R.trace I w) y ↔
      R.digit a R.ops.base = b ∧
      ∀ j : Subtype I, C.model.mem y j = B.move b a w j.val := by
  constructor
  · rintro ⟨he,h⟩
    refine ⟨he,fun j => ?_⟩
    obtain ⟨r,hr,hb⟩ := h j
    exact hb.symm.trans (congrArg (R.digit a) ((C.address_iff B b w j r).mp hr))
  · rintro ⟨he,h⟩
    refine ⟨he,fun j => ?_⟩
    obtain ⟨r,hr⟩ := C.address_exists B b w j
    exact ⟨r,hr,(congrArg (R.digit a) ((C.address_iff B b w j r).mp hr)).trans (h j).symm⟩

include B in
theorem address_unique {b : Bool} {x : R.Domain I} {j r s : Subtype I}
    (hr : C.model.Addressed b x j r) (hs : C.model.Addressed b x j s) : r = s := by
  obtain ⟨w,rfl⟩ := C.onto x
  exact Subtype.ext (((C.address_iff B b w j r).mp hr).trans
    ((C.address_iff B b w j s).mp hs).symm)

include B in
theorem reads_causal {b : Bool} {c x y x' y' : R.Domain I}
    (h : C.model.Reads b c x y) (h' : C.model.Reads b c x' y') (j : Subtype I)
    (he : ∀ l, l < (if b then j else C.model.ops.next j) →
      C.model.mem x l = C.model.mem x' l) :
    C.model.mem y j = C.model.mem y' j := by
  obtain ⟨r,hr,hb⟩ := h.2 j
  obtain ⟨s,hs,hb'⟩ := h'.2 j
  have h' : C.model.Addressed b x' j r :=
    ⟨hr.1,hr.2.1,fun l hl => (hr.2.2 l hl).trans (he _ hl)⟩
  rw [← hb,← hb',C.address_unique B h' hs]

include B in
theorem reads_unique {b : Bool} {c x y y' : R.Domain I}
    (h : C.model.Reads b c x y) (h' : C.model.Reads b c x y') : y = y' :=
  C.model.ext (funext fun j => C.reads_causal B h h' j fun _ _ => rfl)

/-- Two purported winners on opposite sides cannot coexist. Restrict
one joint play through the horizon to obtain conflicting scores. -/
theorem exclusive (N : X) (hn : ∀ j, I j → j < N)
    (duel : ∀ a b : X, ∃ x y : X, ∀ j, j < N →
      R.digit x j = B.move true a y j ∧ R.digit y j = B.move false b x j)
    {P : R.Domain I → R.Domain I → Prop} {b b' : Bool} {c c' : R.Domain I}
    (h : C.model.TapeWins P b c) (h' : C.model.TapeWins P b' c') : b = b' := by
  have no {p q : R.Domain I}
      (ha : C.model.TapeWins P true p) (hb : C.model.TapeWins P false q) : False := by
    obtain ⟨a,rfl⟩ := C.onto p
    obtain ⟨b,rfl⟩ := C.onto q
    obtain ⟨x,y,hp⟩ := duel a b
    have hx := (C.reads_iff B true a y (R.trace I x)).mpr
      ⟨ha.1,fun j => (hp _ (hn _ j.property)).1⟩
    have hy := (C.reads_iff B false b x (R.trace I y)).mpr
      ⟨hb.1,fun j => (hp _ (hn _ j.property)).2⟩
    exact absurd ((hb.2 _ _ hy).mp ((ha.2 _ _ hx).mpr rfl)) (by decide)
  cases b <;> cases b'
  · rfl
  · exact False.elim (no h' h)
  · exact False.elim (no h h')
  · rfl

end Replay.Host.Probe.Cut
