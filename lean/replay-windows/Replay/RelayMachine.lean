module
public import Replay.RelayClock

@[expose] public section

/-! A single causal label for the initial section, clocks and an
arbitrary payload. At time zero copy the second play track. Only
at positive times can the label inspect both selector bits. -/
set_option autoImplicit false
namespace Replay.Host.Relay
open Lower Binary
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}
  {d : ℕ} {N : X} {L : Launch X X X}

def machineRead (D : Label B d) (j : X) (xs : List X) : Prop :=
  let u := xs.getD 0 R.ops.base
  let x := xs.getD 1 R.ops.base
  let y := xs.getD 2 R.ops.base
  (j = R.ops.base → R.digit y j = true) ∧
  (R.ops.next R.ops.base ≤ j →
    (R.digit u (R.ops.next R.ops.base) = false →
      R.digit j R.ops.base = false → R.digit y j = true) ∧
    (R.digit u (R.ops.next R.ops.base) = true →
      (R.digit u R.ops.base = true → D.read j xs) ∧
      (R.digit u R.ops.base = false → clockAt R j u x y)))

/-- The initial section forces every odd bit, including bit one.
Issued sections then carry either a clock or the given payload. -/
def machine (h : R.Laws) (D : Label B d) : Label B d where
  read := machineRead D
  causal := by
    intro j xs ys hx hy he
    unfold machineRead
    simp only [he 2 j le_rfl]
    apply and_congr Iff.rfl
    apply forall_congr'
    intro hj
    rw [he 0 _ hj,he 0 R.ops.base (h.basic.least j),D.causal j xs ys hx hy he,
      clockAt_causal (he 0) (he 1) (he 2)]
  form := by
    intro V _ j xs hj hxs
    have t := B.getD_term xs hxs
    simp only [machineRead,← not_lt]
    exact .conj (.imp (.eq hj (.const _)) (.bit true (t 2) hj))
      (.imp (.neg (.lt hj (.const _)))
        (.conj (.imp (.bit false (t 0) (.const _))
          (.imp (.bit false hj (.const _)) (.bit true (t 2) hj)))
          (.imp (.bit true (t 0) (.const _))
            (.conj (.imp (.bit true (t 0) (.const _)) (D.form j xs hj hxs))
              (.imp (.bit false (t 0) (.const _)) (clockAt_form hj (t 0) (t 1) (t 2)))))))

theorem machine_payload (h : R.Laws) (D : Label B d) (j u : X) (xs : List X)
    (hj : R.ops.next R.ops.base ≤ j) (h1 : R.digit u (R.ops.next R.ops.base) = true)
    (h0 : R.digit u R.ops.base = true) :
    (machine h D).read j (u :: xs) ↔ D.read j (u :: xs) := by
  have ne := ne_of_gt ((h.basic.next_le _ _).mp hj)
  simp [machine,machineRead,ne,hj,h1,h0]

private theorem machine_clock (h : R.Laws) (D : Label B d) (j u x y : X) (zs : List X)
    (hj : R.ops.next R.ops.base ≤ j) (h1 : R.digit u (R.ops.next R.ops.base) = true)
    (h0 : R.digit u R.ops.base = false) :
    (machine h D).read j (u :: x :: y :: zs) ↔ clockAt R j u x y := by
  have ne := ne_of_gt ((h.basic.next_le _ _).mp hj)
  simp [machine,machineRead,ne,hj,h1,h0]

private theorem machine_seed (h : R.Laws) (D : Label B d) (j x y : X) (zs : List X) :
    (machine h D).read j (R.ops.base :: x :: y :: zs) ↔
      (R.digit j R.ops.base = false → R.digit y j = true) := by
  rcases (show R.ops.base ≤ j from h.basic.least j).eq_or_lt with rfl|lt
  · have ne := not_le_of_gt (current h R.ops.base)
    simp [machine,machineRead,B.zero,ne]
  · have le : R.ops.next R.ops.base ≤ j := (h.basic.next_le _ _).mpr lt
    simp [machine,machineRead,B.zero,le,ne_of_gt lt]

/-- A realized label on a horizon containing both selector bits
supplies all control operations, including nonstandard clocks. -/
theorem control [Countable X] {D : Label B d} (h : R.Laws) (ind : Arith.Scheme B)
    (hn : R.ops.next R.ops.base < N) (real : Realizes (machine h D) N L)
    (agree : ∀ u v, (∀ j, j < N → R.digit u j = R.digit v j) → L u = L v) :
    Control L R N := by
  refine ⟨agree,fun a w => (real _ a w).2.2.1,?_,?_,?_⟩
  · intro a w zs j hj odd
    obtain ⟨_,_,_,v,_,out⟩ := real R.ops.base a w
    apply (out zs j hj).mpr
    rw [machine_seed]
    simp [odd]
  · intro a ha w hw zs j hj
    obtain ⟨_,_,_,v,_,out⟩ := real R.ops.base a w
    simp only [ha,↓reduceIte] at out
    apply Bool.eq_iff_iff.mpr
    rw [out zs j hj,machine_seed]
    cases e : R.digit j R.ops.base with
    | false => simp
    | true => simp [hw j hj e]
  · intro m hm bound even
    obtain ⟨u,iu,h0,clock⟩ := clock_word ind.induction h hm bound even
    refine ⟨u,iu,fun a => clockRows_of ind.induction h bound a (L u a) ?_⟩
    intro w
    obtain ⟨_,_,side,v,answer,out⟩ := real u a w
    refine ⟨side,v,answer,fun zs j hj hjN => ?_⟩
    rw [out zs j hjN,machine_clock h D _ _ _ _ _ (hm.le.trans hj) (iu.one h hn) h0]
    exact clock _ _ j hj hjN

end Replay.Host.Relay
