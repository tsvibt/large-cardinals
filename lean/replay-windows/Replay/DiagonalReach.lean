module
public import Replay.DiagonalCore
public import Replay.DiagonalBounds
public import Replay.CertificateAtoms

@[expose] public section

/-! Internally generated suffixes. The supplied tables can contain
junk. Restrict to the intersection of the coded sets containing the
empty suffix and closed under prepending a word. The register L
bounds the addresses, so every first-order invariant can be tested
by one of these codes. -/
set_option autoImplicit false
namespace Replay.Host.Diagonal
open Uniform Binary
variable {X : Type} [LinearOrder X] {R : Probe X} (B : Binary R) (U : Spec X)

def member (R : Probe X) (M i Z : X) : Prop := R.digit M (R.pack [i,Z]) = true

def invariant (M : X) : Prop :=
  member R M R.ops.base R.ops.base ∧
    ∀ i Z x, i < U.D → rep B U i Z → member R M i Z →
      member R M (R.ops.next i) (R.pair (B.key x U.N) Z)

def Reach (i Z : X) : Prop :=
  rep B U i Z ∧ ∀ M, invariant B U M → member R M i Z

variable {B U}
section
variable {V : Type} [Frame X V] {m i z : V → X}

theorem member_form (hm : B.Term m) (hi : B.Term i) (hz : B.Term z) :
    B.Form (fun t => member R (m t) (i t) (z t)) :=
  .bit true hm (hi.pair (hz.pair (.const R.ops.base)))

theorem invariant_form (U : Spec X) (hm : B.Term m) :
    B.Form (fun t => invariant B U (m t)) := by
  unfold invariant
  apply Form.conj (member_form hm (.const _) (.const _))
  apply Form.all
  apply Form.all
  apply Form.all
  have hi : B.Term (fun v : X × X × X × V => v.2.2.1) := .lift (.lift .top)
  have hz : B.Term (fun v : X × X × X × V => v.2.1) := .lift .top
  exact .imp (.lt hi (.const _)) (.imp (member_form (.const U.L) hi hz)
    (.imp (member_form hm.lift.lift.lift hi hz)
      (member_form hm.lift.lift.lift hi.next ((Term.key .top (.const U.N)).pair hz))))

theorem reach_form (U : Spec X) (hi : B.Term i) (hz : B.Term z) :
    B.Form (fun t => Reach B U (i t) (z t)) := by
  unfold Reach
  apply Form.conj (member_form (.const U.L) hi hz)
  apply Form.all
  exact .imp (invariant_form U .top) (member_form .top hi.lift hz.lift)
end

variable (hc : closed B U)

include hc in
theorem nil : Reach B U R.ops.base R.ops.base :=
  ⟨hc.1,fun _ hm => hm.1⟩

include hc in
theorem cons {i Z : X} (hi : i < U.D) (hr : Reach B U i Z) (x : X) :
    Reach B U (R.ops.next i) (R.pair (B.key x U.N) Z) :=
  ⟨(hc.2.2.2 i Z x hi).1 hr.1,fun M hm => hm.2 i Z x hi hr.1 (hr.2 M hm)⟩

variable [Countable X] (h : R.Laws) (ind : Arith.Scheme B)
include hc h ind

theorem reach_induction (P : X → X → Prop)
    (form : ∀ {V : Type} [Frame X V] {i z : V → X}, B.Term i → B.Term z →
      B.Form (fun v => P (i v) (z v)))
    (base : P R.ops.base R.ops.base)
    (step : ∀ i Z x, i < U.D → P i Z → P (R.ops.next i) (R.pair (B.key x U.N) Z))
    {i Z : X} (hr : Reach B U i Z) : P i Z := by
  let cell := fun j => ∃ k Y, R.pack [k,Y] = j ∧ P k Y
  have f : ∀ {V : Type} [Frame X V] {j : V → X}, B.Term j → B.Form (fun v => cell (j v)) := by
    intro V _ j hj
    unfold cell
    apply Form.ex
    apply Form.ex
    exact .conj (.eq ((Term.lift .top).pair (Term.pair .top (.const R.ops.base)))
      hj.lift.lift) (form (.lift .top) .top)
  obtain ⟨M,hM⟩ := B.word_of_form ind.induction h cell f U.L
  have read (k Y) (hy : rep B U k Y) : member R M k Y ↔ P k Y := by
    rw [member,hM _ (digit_lt h ind hy)]
    refine ⟨?_,fun e => ⟨k,Y,rfl,e⟩⟩
    rintro ⟨l,W,he,hp⟩
    have e := Binary.pack_inj (B.pairing ind.induction h) (by rfl) he
    simp only [List.cons.injEq,and_true] at e
    obtain ⟨rfl,rfl⟩ := e
    exact hp
  apply (read i Z hr.1).mp
  apply hr.2 M
  refine ⟨(read _ _ hc.1).mpr base,?_⟩
  intro k Y x hk hy hm
  exact (read _ _ ((hc.2.2.2 k Y x hk).1 hy)).mpr (step k Y x hk ((read _ _ hy).mp hm))

/-- Even for a nonstandard suffix, a new word can be appended while
preserving internal generation. Prepending and appending commute. -/
theorem reach_append {i Z : X} (hr : Reach B U i Z) (hi : i < U.D) (w : X) :
    ∃ Y, add B U i Z w Y ∧ Reach B U (R.ops.next i) Y := by
  let P := fun j z => j < U.D → ∃ Y, add B U j z w Y ∧ Reach B U (R.ops.next j) Y
  suffices P i Z from this hi
  refine reach_induction hc h ind P ?_ ?_ ?_ hr
  · intro V _ j z hj hz
    unfold P
    apply Form.imp (.lt hj (.const _))
    apply Form.ex
    exact .conj (.bit true (.const U.J) (hj.lift.pair (hz.lift.pair
      ((Term.const (B.key w U.N)).pair (Term.pair .top (.const R.ops.base))))))
      (reach_form U hj.next.lift .top)
  · intro lt
    exact ⟨_,hc.2.1 w,cons hc lt (nil hc) w⟩
  intro j z x lt ih lt'
  obtain ⟨Y,ha,hy⟩ := ih lt
  exact ⟨_,(hc.2.2.2 j z x lt).2.1 w Y ha,cons hc lt' hy x⟩

/-- A second, independently supplied view table gives a bound on
the suffix codes needed from the real one. The board can therefore
be fixed before receiving its own certificate. -/
theorem shared_view {H : X} (hc₀ : closed B {U with H := H})
    {i Z : X} (hr : Reach B U i Z) {j : X} (hj : j < U.N) :
    ∃ Y, view B U i Z j Y ∧ Y ≤ H := by
  let P := fun k z => ∃ Y, view B U k z j Y ∧ view B {U with H := H} k z j Y
  have hv : P i Z := by
    refine reach_induction hc h ind P ?_ ⟨_,hc.2.2.1 j hj,hc₀.2.2.1 j hj⟩ ?_ hr
    · intro V _ k z hk hz
      unfold P
      apply Form.ex
      have addr : B.Term (fun v : X × V => R.pack [k v.2,z v.2,j,v.1]) :=
        hk.lift.pair (hz.lift.pair ((Term.const j).pair (Term.pair .top (.const R.ops.base))))
      exact .conj (.bit true (.const U.H) addr) (.bit true (.const H) addr)
    rintro k z x lt ⟨Y,hy,hy'⟩
    exact ⟨_,(hc.2.2.2 k z x lt).2.2 j Y hy,(hc₀.2.2.2 k z x lt).2.2 j Y hy'⟩
  obtain ⟨Y,hy,hy'⟩ := hv
  refine ⟨Y,hy,le_trans ?_ (digit_lt h ind hy').le⟩
  exact (left_le h ind Y R.ops.base).trans ((right_le h ind j _).trans
    ((right_le h ind Z _).trans (right_le h ind i _)))

end Replay.Host.Diagonal
