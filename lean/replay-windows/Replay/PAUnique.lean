module
public import Replay.PAEliminate
public import Replay.ClockTable
public import Replay.Reify

@[expose] public section

/-! Uniqueness of the binary expansion on a fixed PA reduct. To compare
possibly nonstandard positions we specify one first-order induction formula
in the original expansion. It refers to the other expansion by its graphs. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith
variable {X : Type} [LinearOrder X] {A R : Probe X}
  {B : Binary A} {C : Binary R} {g : Graphs}

theorem expansion_power (h : A.Laws) (ind : Arith.Scheme B) (l : R.Laws)
    (j : g.Interprets A B.key C) : A.exp = R.exp := by
  let σ : ℕ → Tm Empty := push (.var 0) (fun _ => .power (.var 0))
  let p := sub σ g.power
  let ρ := fun _ : ℕ => A.ops.base
  have test (x : X) :
      Fm.eval B Empty.elim (push x ρ) p ↔ R.exp x = A.exp x := by
    unfold p
    rw [← Fm.raw_eval,raw_sub,j.power]
    rfl
  have zero : R.exp A.ops.base = A.exp A.ops.base := by
    have hz : A.exp A.ops.base = A.ops.next A.ops.base := h.basic.exp_zero
    rw [hz,j.same]
    exact l.basic.exp_zero
  have step (x : X) (hx : R.exp x = A.exp x) :
      R.exp (A.ops.next x) = A.exp (A.ops.next x) := by
    have e : A.exp (A.ops.next x) = A.ops.plus (A.exp x) (A.exp x) := h.basic.exp_next x
    rw [e,j.same,← hx]
    exact l.basic.exp_next x
  funext x
  exact ((test x).mp (ind p ρ ((test _).mpr zero)
    (fun t ht => (test _).mpr (step t ((test _).mp ht))) x)).symm

variable [Countable X]

theorem expansion_digit (h : A.Laws) (ind : Arith.Scheme B) (l : R.Laws)
    (j : g.Interprets A B.key C) : A.digit = R.digit := by
  let p := Fm.all (Axioms.both (.bit true (.var 0) (.var 1)) g.bit)
  let ρ := fun _ : ℕ => A.ops.base
  have test (i : X) : Fm.eval B Empty.elim (push i ρ) p ↔ ∀ w, A.digit w i = R.digit w i := by
    rw [← Fm.raw_eval]
    simp only [p,Axioms.both,Fm.raw,j.bit,Tm.raw,push,← iff_iff_implies_and_implies]
    exact forall_congr' fun _ => Bool.eq_iff_iff.symm
  have prep (b : Bool) (x : X) : Binary.Low.prepend A b x = Binary.Low.prepend R b x := by
    simp only [Binary.Low.prepend,Binary.Low.dbl,j.same]
  have zero (w : X) : A.digit w A.ops.base = R.digit w A.ops.base := by
    obtain ⟨b,x,rfl⟩ := Binary.Low.split ind.induction h w
    rw [Binary.Low.head h,prep,j.same,Binary.Low.head l]
  have step (i : X) (hi : ∀ w, A.digit w i = R.digit w i) (w : X) :
      A.digit w (A.ops.next i) = R.digit w (A.ops.next i) := by
    obtain ⟨b,x,rfl⟩ := Binary.Low.split ind.induction h w
    rw [Binary.Low.tail h,prep,j.same,Binary.Low.tail l,hi]
  funext w i
  exact (test i).mp (ind p ρ ((test _).mpr zero)
    (fun t ht => (test _).mpr (step t ((test _).mp ht))) i) w

theorem expansion_key (h : A.Laws) (ind : Arith.Scheme B) (l : R.Laws)
    (j : g.Interprets A B.key C) : B.key = C.key := by
  have pow := expansion_power h ind l j
  have bit := expansion_digit h ind l j
  funext w i
  have range := B.range w i
  rw [pow,j.same] at range
  apply C.unique w i _ range.1 range.2
  intro k hk
  rw [← bit]
  exact B.low w i k hk

theorem expansion_dec (h : A.Laws) (ind : Arith.Scheme B) (l : R.Laws)
    (j : g.Interprets A B.key C) : A.dec = R.dec := by
  have bit := expansion_digit h ind l j
  funext w t
  by_cases he : ∃ i ≤ t, A.digit w i = true
  · obtain ⟨i,hi,hit⟩ := he
    obtain ⟨x,hx,h1,h0⟩ := Binary.first_one ind.induction h w i hit
    rw [B.first w t x (hx.trans hi) h1 h0]
    rw [bit] at h1 h0
    exact (C.first w t x (hx.trans hi) h1 h0).symm
  · have silent : ∀ i ≤ t, A.digit w i = false :=
      fun i hi => Bool.eq_false_iff.mpr (fun hit => he ⟨i,hi,hit⟩)
    rw [B.decode w t silent,j.same]
    rw [bit] at silent
    exact (C.decode w t silent).symm

/-- Every arithmetic formula has the same truth in the original
expansion and the one defined by the interpreting graphs. -/
theorem expansion_eq (h : A.Laws) (ind : Arith.Scheme B) (l : R.Laws)
    (j : g.Interprets A B.key C) : ∀ p : Fm Empty, ∀ ρ,
    Fm.eval B Empty.elim ρ p ↔ Fm.eval C Empty.elim ρ p := by
  have pow := expansion_power h ind l j
  have bit := expansion_digit h ind l j
  have key := expansion_key h ind l j
  have dec := expansion_dec h ind l j
  have term (ρ : ℕ → X) (t : Tm Empty) :
      Tm.eval B Empty.elim ρ t = Tm.eval C Empty.elim ρ t := by
    induction t <;> simp_all only [Tm.eval,j.same]
  intro p
  induction p with
  | all p ih => exact fun ρ => forall_congr' fun x => ih (push x ρ)
  | ex p ih => exact fun ρ => exists_congr fun x => ih (push x ρ)
  | neg p ih => exact fun ρ => not_congr (ih ρ)
  | conj p q ih jh => exact fun ρ => and_congr (ih ρ) (jh ρ)
  | imp p q ih jh => exact fun ρ => imp_congr (ih ρ) (jh ρ)
  | _ => intro ρ; simp only [Fm.eval,term,bit]

end Replay.Host.PA
