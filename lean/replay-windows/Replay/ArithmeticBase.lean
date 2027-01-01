module
public import Replay.Syntax
public import Replay.HostRestriction

@[expose] public section

/-! The finite arithmetic axioms of the replay verifier. A raw
interpretation assigns functions to the symbols before any arithmetic
conditions on them have been imposed. -/
set_option autoImplicit false
namespace Replay.Host.Arith
variable {X : Type} {R : Probe X}

def Tm.raw (R : Probe X) (key : X → X → X) (ρ : ℕ → X) : Tm Empty → X
  | .var i => ρ i
  | .param p => Empty.elim p
  | .zero => R.ops.base
  | .next a => R.ops.next (raw R key ρ a)
  | .add a b => R.ops.plus (raw R key ρ a) (raw R key ρ b)
  | .mul a b => R.ops.times (raw R key ρ a) (raw R key ρ b)
  | .power a => R.exp (raw R key ρ a)
  | .key a b => key (raw R key ρ a) (raw R key ρ b)
  | .dec a b => R.dec (raw R key ρ a) (raw R key ρ b)

variable [LinearOrder X]

def Fm.raw (R : Probe X) (key : X → X → X) (ρ : ℕ → X) : Fm Empty → Prop
  | .lt a b => a.raw R key ρ < b.raw R key ρ
  | .eq a b => a.raw R key ρ = b.raw R key ρ
  | .bit b w i => R.digit (w.raw R key ρ) (i.raw R key ρ) = b
  | .same w v i j => R.digit (w.raw R key ρ) (i.raw R key ρ) =
      R.digit (v.raw R key ρ) (j.raw R key ρ)
  | .neg p => ¬ raw R key ρ p
  | .conj p q => raw R key ρ p ∧ raw R key ρ q
  | .imp p q => raw R key ρ p → raw R key ρ q
  | .all p => ∀ x, raw R key (push x ρ) p
  | .ex p => ∃ x, raw R key (push x ρ) p

theorem Tm.raw_eval (B : Binary R) (ρ : ℕ → X) (t : Tm Empty) :
    Tm.raw R B.key ρ t = Tm.eval B Empty.elim ρ t := by
  induction t <;> simp_all only [raw, eval]

theorem Fm.raw_eval (B : Binary R) (ρ : ℕ → X) (p : Fm Empty) :
    Fm.raw R B.key ρ p ↔ Fm.eval B Empty.elim ρ p := by
  induction p generalizing ρ <;> simp_all only [raw, eval, Tm.raw_eval]

namespace Axioms

def le (x y : Tm Empty) : Fm Empty := .neg (.lt y x)

def both (p q : Fm Empty) : Fm Empty := .conj (.imp p q) (.imp q p)

def conjoin : List (Fm Empty) → Fm Empty
  | [] => .eq .zero .zero
  | p :: ps => .conj p (conjoin ps)

def basic : Fm Empty :=
  let x : Tm Empty := .var 0
  let y : Tm Empty := .var 1
  conjoin [
    .all (.neg (.eq (.next x) .zero)),
    .all (.all (.imp (.eq (.next y) (.next x)) (.eq y x))),
    .all (.imp (.neg (.eq x .zero)) (.ex (.eq (.next x) y))),
    .all (.eq (.add x .zero) x),
    .all (.all (.eq (.add y (.next x)) (.next (.add y x)))),
    .all (.eq (.mul x .zero) .zero),
    .all (.all (.eq (.mul y (.next x)) (.add (.mul y x) y))),
    .all (le .zero x),
    .all (.all (both (le (.next y) x) (.lt y x))),
    .eq (.power .zero) (.next .zero),
    .all (.eq (.power (.next x)) (.add (.power x) (.power x))),
    .all (.conj (.bit false (.add x x) .zero) (.bit true (.next (.add x x)) .zero)),
    .all (.all (.conj (.same (.add y y) y (.next x) x)
      (.same (.next (.add y y)) y (.next x) x)))]

variable (R : Probe X) (key : X → X → X) (ρ : ℕ → X)

theorem raw_basic : Fm.raw R key ρ basic ↔ R.ambient.Basic := by
  simp only [basic, conjoin, le, both, Fm.raw, Tm.raw, push, not_lt, eq_self, and_true,
    ← iff_iff_implies_and_implies]
  constructor
  · rintro ⟨nz, inj, pred, az, an, mz, mn, least, ord, ez, en, parity, shift⟩
    exact ⟨nz, fun {_ _} => inj _ _, pred, az, an, mz, mn, least, ord, ez, en, parity, shift⟩
  · intro h
    exact ⟨h.succ_ne_zero, fun _ _ he => h.succ_inj he, h.pred, h.add_zero, h.add_next,
      h.mul_zero, h.mul_next, h.least, h.next_le, h.exp_zero, h.exp_next, h.parity, h.shift⟩

/-- Replacing the maximum by an arbitrary upper bound keeps the
language free of an extra function symbol. -/
def laws : Fm Empty :=
  let x : Tm Empty := .var 2
  let y : Tm Empty := .var 1
  let z : Tm Empty := .var 0
  let bound : Tm Empty := .power (.power z)
  .conj basic (.conj
    (.all (.all (.imp (le y z) (le (.power y) (.power z)))))
    (.all (.all (.all (.imp (le x z) (.imp (le y z)
      (.conj (le (.add x y) bound) (le (.mul x y) bound))))))))

theorem raw_laws : Fm.raw R key ρ laws ↔ R.Laws := by
  simp only [laws, le, Fm.raw, raw_basic, Tm.raw, push, not_lt]
  constructor
  · rintro ⟨hb, hm, hu⟩
    exact ⟨hb, fun {_ _} => hm _ _,
      fun x y => (hu x y (max x y) (le_max_left _ _) (le_max_right _ _)).1,
      fun x y => (hu x y (max x y) (le_max_left _ _) (le_max_right _ _)).2⟩
  · intro h
    refine ⟨h.basic, fun _ _ he => h.mono he, fun x y z hx hy => ?_⟩
    have ht := h.mono (h.mono (max_le hx hy))
    exact ⟨(h.plusBound x y).trans ht, (h.timesBound x y).trans ht⟩

def write (b : Bool) : Fm Empty :=
  .all (.all (.ex (.conj (.bit b (.var 0) (.var 1))
    (.all (.imp (.lt (.var 0) (.var 2)) (.same (.var 1) (.var 3) (.var 0) (.var 0)))))))

def binary : Fm Empty :=
  let x : Tm Empty := .var 0
  let y : Tm Empty := .var 1
  let z : Tm Empty := .var 2
  let w : Tm Empty := .var 3
  conjoin [
    .all (.bit false .zero x),
    .all (.all (both (.bit true (.power y) x) (.eq x y))),
    .all (.all (.conj (le (.power x) (.key y x)) (.lt (.key y x) (.power (.next x))))),
    .all (.all (.all (.imp (.lt x y) (.same (.key z y) z x x)))),
    .all (.all (.all (.imp (le (.power y) x) (.imp (.lt x (.power (.next y)))
      (.imp (.all (.imp (.lt x z) (.same y w x x))) (.eq x (.key z y))))))),
    write false,
    write true,
    .all (.all (.imp (.all (.imp (le x y) (.bit false z x))) (.eq (.dec y x) .zero))),
    .all (.all (.all (.imp (le x y) (.imp (.bit true z x)
      (.imp (.all (.imp (.lt x y) (.bit false w x))) (.eq (.dec z y) x))))))]

theorem raw_binary : Fm.raw R key ρ binary ↔ ∃ B : Binary R, B.key = key := by
  simp only [binary, write, conjoin, le, both, Fm.raw, Tm.raw, push, not_lt, eq_self, and_true,
    ← iff_iff_implies_and_implies]
  constructor
  · rintro ⟨zero, single, range, low, unique, wf, wt, decode, first⟩
    refine ⟨⟨key, zero, single, range, low, unique, ?_, decode, first⟩, rfl⟩
    intro u i b
    cases b with
    | false => exact wf u i
    | true => exact wt u i
  · rintro ⟨B, rfl⟩
    exact ⟨B.zero, B.single, B.range, B.low, B.unique, fun u i => B.write u i false,
      fun u i => B.write u i true, B.decode, B.first⟩

end Axioms

def base : Fm Empty := .conj Axioms.laws Axioms.binary

theorem raw_base (R : Probe X) (key : X → X → X) (ρ : ℕ → X) :
    Fm.raw R key ρ base ↔ R.Laws ∧ ∃ B : Binary R, B.key = key :=
  and_congr (Axioms.raw_laws R key ρ) (Axioms.raw_binary R key ρ)

end Replay.Host.Arith
