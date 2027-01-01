module
public import Replay.Peano
public import Replay.HostRestriction

@[expose] public section

/-! Least-mark decoding on a cut. Bounded search takes place in the
host, which can see marks outside the cut. If no visible mark exists,
every prefix ending at a cut time decodes to zero. -/
set_option autoImplicit false
namespace Replay.Host.Probe.Cut
variable {X : Type} [LinearOrder X] {R : Probe X} {I : X → Prop} (C : R.Cut I)

/-- The value depends only on the trace, with no choice of a host name. -/
noncomputable def decode (y : R.Domain I) : Subtype I := by
  classical
  exact if h : ∃ j, C.model.mem y j = true ∧
      ∀ i, i < j → C.model.mem y i = false then h.choose else C.model.ops.base

variable (B : Binary R)
    (least : ∀ w j, R.digit w j = true →
      ∃ l, l ≤ j ∧ R.digit w l = true ∧ ∀ i, i < l → R.digit w i = false)

include B least

/-- Whenever the decoder has reached its answer, the host calculation at
that time agrees with it for every representative. -/
theorem decode_spec (w : X) :
    let y := R.trace I w
    let k := C.decode y
    ((∃ j, C.model.mem y j = true) →
      C.model.mem y k = true ∧ ∀ i, i < k → C.model.mem y i = false) ∧
    ((¬ ∃ j, C.model.mem y j = true) → k = C.model.ops.base) ∧
    ∀ t : Subtype I, k ≤ t → R.dec w t.val = k.val := by
  classical
  let y := R.trace I w
  let first := fun j => C.model.mem y j = true ∧ ∀ i, i < j → C.model.mem y i = false
  by_cases h : ∃ j, C.model.mem y j = true
  · obtain ⟨j,hj⟩ := h
    obtain ⟨l,hl,hb,hp⟩ := least w j.val hj
    have e : ∃ l, first l := ⟨⟨l,C.down _ _ j.property hl⟩,hb,fun i hi => hp i.val hi⟩
    have he : first (C.decode y) := by
      rw [decode,dite_eq_left e]
      exact e.choose_spec
    refine ⟨fun _ => he,fun hn => (hn ⟨j,hj⟩).elim,fun t ht => ?_⟩
    apply B.first _ _ _ ht he.1
    intro i hi
    exact he.2 ⟨i,C.down _ _ (C.decode y).property hi.le⟩ hi
  · have e : ¬ ∃ l, first l := fun ⟨l,hl⟩ => h ⟨l,hl.1⟩
    have he : C.decode y = C.model.ops.base := by rw [decode,dite_eq_right e]
    refine ⟨fun hy => (h hy).elim,fun _ => he,fun t _ => ?_⟩
    rw [he]
    apply B.decode
    intro i hi
    exact Bool.eq_false_iff.mpr fun hb => h ⟨⟨i,C.down _ _ t.property hi⟩,hb⟩

theorem agreement : R.Agreement C.model (R.trace I) C.decode where
  base := rfl
  next _ := rfl
  plus _ _ := rfl
  times _ _ := rfl
  exp _ := rfl
  digit _ _ := rfl
  empty := rfl
  mem _ _ := rfl
  down := C.down
  dec w := ⟨C.decode (R.trace I w),(C.decode_spec B least w).2.2⟩

theorem first_decode {y : R.Domain I} (he : ∃ j, C.model.mem y j = true) :
    C.model.mem y (C.decode y) = true ∧
    ∀ i, i < C.decode y → C.model.mem y i = false := by
  obtain ⟨w,rfl⟩ := C.onto y
  exact (C.decode_spec B least w).1 he

theorem decode_first {y : R.Domain I} {j : Subtype I} (hj : C.model.mem y j = true)
    (hp : ∀ i, i < j → C.model.mem y i = false) : C.decode y = j := by
  obtain ⟨hb,hf⟩ := C.first_decode B least ⟨j,hj⟩
  rcases lt_trichotomy (C.decode y) j with h|h|h
  · exact absurd (hb.symm.trans (hp _ h)) (by decide)
  · exact h
  · exact absurd (hj.symm.trans (hf _ h)) (by decide)

theorem decode_empty : C.decode C.model.empty = C.model.ops.base := by
  apply (C.decode_spec B least R.ops.base).2.1
  rintro ⟨j,hj⟩
  exact absurd (hj.symm.trans (B.zero j.val)) (by decide)

theorem decode_ask (j : Subtype I) : C.decode (R.trace I (R.exp j.val)) = j := by
  refine C.decode_first B least ?_ ?_
  · exact (B.single j.val j.val).mpr rfl
  intro i hi
  exact Bool.eq_false_iff.mpr fun h =>
    (ne_of_lt hi) (Subtype.ext ((B.single j.val i.val).mp h))

theorem decode_onto : Function.Surjective C.decode :=
  fun j => ⟨_,C.decode_ask B least j⟩

end Replay.Host.Probe.Cut

namespace Replay.Host.Binary
open Logic Product.Family
variable {X : Type} [LinearOrder X] {R : Probe X} (B : Binary R)

/-- Letting the time and all input words be arbitrary first-order terms
in an ambient tuple, the observation is still a first-order predicate. -/
theorem atom_form {V : Type} [Frame X V] {time : V → X} (ht : B.Term time)
    (a : Logic.Relation) (xs : V → List X)
    (hx : ∀ i, B.Term (fun z => (xs z).getD i R.ops.base)) :
    B.Form (fun z => R.observe (time z) a (xs z)) := by
  have hd (i : ℕ) := Term.dec (hx i) ht
  cases a with
  | isZero => exact .eq (hd 0) (.const _)
  | succ => exact .eq (.next (hd 0)) (hd 1)
  | plus => exact .eq (.add (hd 0) (hd 1)) (hd 2)
  | times => exact .eq (.mul (hd 0) (hd 1)) (hd 2)
  | power => exact .eq (.power (hd 0)) (hd 1)
  | bit => exact .bit true (hd 0) (hd 1)
  | eq => exact .eq (hd 0) (hd 1)
  | lt => exact .lt (hd 0) (hd 1)
  | has =>
    simp only [Probe.observe,← not_lt]
    exact .ex (.conj (.neg (.lt (.lift ht) .top)) (.bit true (.lift (hx 0)) .top))
  | mem =>
    simp only [Probe.observe,← not_lt]
    exact .conj (.neg (.lt ht (hd 0))) (.bit true (hx 1) (hd 0))
  | after =>
    simp only [Probe.observe,← not_lt]
    exact .conj (.neg (.lt ht (.next (hd 0)))) (.bit true (hx 1) (.next (hd 0)))

theorem test_form {V : Type} [Frame X V] {time : V → X} (ht : B.Term time)
    (T : TestMatrix) (xs : V → List X)
    (hx : ∀ i, B.Term (fun z => (xs z).getD i R.ops.base)) :
    B.Form (fun z => T.eval (R.observe (time z)) R.ops.base (xs z)) := by
  induction T with
  | atom a args =>
    apply B.atom_form ht a (fun z => args.map fun i => (xs z).getD i R.ops.base)
    intro i
    by_cases hi : i < args.length
    · simpa only [List.getD_eq_getElem?_getD,List.getElem?_map,
        List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some] using hx args[i]
    · simp only [List.getD_eq_getElem?_getD,List.getElem?_map,
        List.getElem?_eq_none (le_of_not_gt hi),Option.map_none,Option.getD_none]
      exact .const _
  | neg p ih => exact .neg ih
  | conj p q ih jh => exact .conj ih jh

/-- The actual time-variable predicate for one fixed tuple of host words,
ready to use in finite comprehension. -/
theorem matrix_definable (T : TestMatrix) (xs : List X) :
    B.Form (fun t => T.eval (R.observe t) R.ops.base xs) :=
  B.test_form .input T (fun _ => xs) fun _ => .const _


variable (least : ∀ w j, R.digit w j = true →
  ∃ l, l ≤ j ∧ R.digit w l = true ∧ ∀ i, i < l → R.digit w i = false)
include B least

theorem dec_prefix {t x y : X}
    (he : ∀ i, i ≤ t → R.digit x i = R.digit y i) :
    R.dec x t = R.dec y t := by
  by_cases h : ∃ i ≤ t, R.digit x i = true
  · obtain ⟨i,hi,hb⟩ := h
    obtain ⟨j,hj,hx,hp⟩ := least x i hb
    have hle := le_trans hj hi
    exact (B.first x t j hle hx hp).trans
      (B.first y t j hle ((he _ hle).symm.trans hx)
        (fun k hk => (he _ (le_trans hk.le hle)).symm.trans (hp _ hk))).symm
  · have hf : ∀ i, i ≤ t → R.digit x i = false :=
      fun i hi => Bool.eq_false_iff.mpr fun hb => h ⟨i,hi,hb⟩
    exact (B.decode x t hf).trans
      (B.decode y t (fun i hi => (he i hi).symm.trans (hf i hi))).symm

theorem atom_prefix {t : X} (a : Logic.Relation) {xs ys : List X}
    (he : ∀ i j, j ≤ t → R.digit (xs.getD i R.ops.base) j = R.digit (ys.getD i R.ops.base) j) :
    R.observe t a xs ↔ R.observe t a ys := by
  have hd (i : ℕ) := B.dec_prefix least (he i)
  cases a with
  | has =>
    simp only [Probe.observe]
    exact exists_congr fun i => and_congr_right fun hi => by rw [he 0 i hi]
  | mem | after =>
    simp only [Probe.observe,hd]
    apply and_congr_right
    intro h
    rw [he 1 _ h]
  | isZero | succ | plus | times | power | bit | eq | lt =>
    simp only [Probe.observe,hd]

/-- Prefix causality for coded words, including all legal history tracks.
The argument only needs bounded minimization for the first true bit. -/
theorem matrix_causal {t : X} (T : TestMatrix) {xs ys : List X}
    (he : ∀ i j, j ≤ t → R.digit (xs.getD i R.ops.base) j = R.digit (ys.getD i R.ops.base) j) :
    T.eval (R.observe t) R.ops.base xs ↔ T.eval (R.observe t) R.ops.base ys := by
  induction T with
  | atom a args =>
    rw [Matrix.eval,Matrix.eval]
    apply B.atom_prefix least
    intro i j hj
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases args[i]? with
    | none => rfl
    | some k => exact he k j hj
  | neg p ih => exact not_congr ih
  | conj p q ih jh => exact and_congr ih jh

end Replay.Host.Binary
