module
public import ReplaySteel.FiniteParameters
public import Replay.PAConservative

@[expose] public section
/-! The same PA graphs on arbitrary small binary models. -/
namespace ReplaySteel.FiniteParameters
open Replay.Host Replay.Host.Arith Replay.Host.PA
variable {X : Type} [LinearOrder X] {A R : Probe X} {B : Binary A} {C : Binary R}

theorem split_digit (h : A.Laws) (ind : Arith.Scheme B) (w : X) :
    ∃ b y, w = Binary.Low.prepend A b y := by
  obtain ⟨basic,s⟩ := reduct h ind
  let d : Tm Empty := .add (.var 0) (.var 0)
  have i := s (.ex (.imp (.neg (.eq (.var 1) d)) (.eq (.var 1) (.next d))))
    (by simp [d,PA.Pure,PureTm]) (fun _ => A.ops.base)
  simp only [d,Fm.raw,Tm.raw,push,← or_iff_not_imp_left] at i
  have step (x : X) (e : ∃ y, x = A.ops.plus y y ∨ x = A.ops.next (A.ops.plus y y)) :
      ∃ y, A.ops.next x = A.ops.plus y y ∨ A.ops.next x = A.ops.next (A.ops.plus y y) := by
    obtain ⟨y,rfl|rfl⟩ := e
    · exact ⟨y,.inr rfl⟩
    exact ⟨A.ops.next y,.inl (by rw [basic.add_next,PA.Algebra.next_add basic s])⟩
  obtain ⟨y,e|e⟩ := i ⟨_,.inl (basic.add_zero _).symm⟩ step w
  · exact ⟨false,y,e⟩
  exact ⟨true,y,e⟩

/-- As in PA.expansion_digit, induct on positions with the bit graph as a formula. -/
theorem digit_unique {g : Graphs} (h : A.Laws) (ind : Arith.Scheme B) (l : R.Laws)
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
    obtain ⟨b,x,rfl⟩ := split_digit h ind w
    rw [Binary.Low.head h,prep,j.same,Binary.Low.head l]
  have step (i : X) (hi : ∀ w, A.digit w i = R.digit w i) (w : X) :
      A.digit w (A.ops.next i) = R.digit w (A.ops.next i) := by
    obtain ⟨b,x,rfl⟩ := split_digit h ind w
    rw [Binary.Low.tail h,prep,j.same,Binary.Low.tail l,hi]
  funext w i
  exact (test i).mp (ind p ρ ((test _).mpr zero)
    (fun t ht => (test _).mpr (step t ((test _).mp ht))) i) w

/-- No enumeration of the host. Use the constructed expansion's own
first-index theorem for decoding, including the all-zero case. -/
theorem interprets (h : A.Laws) (ind : Arith.Scheme B) :
    definitions.Interprets A B.key B := by
  obtain ⟨basic,s⟩ := reduct h ind
  obtain ⟨ring,ordered,disc,ho⟩ := semiring basic s
  let i := induction_of_scheme ho B.key s
  let E := powers i
  have j : definitions.Interprets A B.key (E.binary i) :=
    graphs_correct E i ho GraphDefs.pure_power
      (fun ρ => (GraphDefs.raw_power ho B.key ρ).trans (exp_iff i _ _))
  have pow := expansion_power h ind (E.laws i) j
  have bit := digit_unique h ind (E.laws i) j
  have key : B.key = (E.binary i).key := by
    funext w k
    have range := B.range w k
    rw [pow,j.same] at range
    apply (E.binary i).unique w k _ range.1 range.2
    intro t ht
    rw [← bit]
    exact B.low w k t ht
  have dec : A.dec = E.probe.dec := by
    funext w t
    have e := (E.dec_iff i w t _).1 (Eq.refl (E.probe.dec w t))
    rw [← bit] at e
    rcases e with ⟨eq,silent⟩|⟨le,hit,off⟩
    · rw [B.decode w t silent,j.same,eq]
      rfl
    exact B.first w t _ le hit off
  exact ⟨rfl,fun ρ => by rw [j.power,pow],fun ρ => by rw [j.key,key],
    fun ρ => by rw [j.dec,dec],fun ρ => by rw [j.bit,bit]⟩

theorem raw_translate (h : A.Laws) (ind : Arith.Scheme B) (ρ : ℕ → X) (p : Fm Empty) :
    Fm.raw A B.key ρ (PA.translate p) ↔ Fm.eval B Empty.elim ρ p :=
  (interprets h ind).eval ρ p

end ReplaySteel.FiniteParameters
