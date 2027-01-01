module
public import Replay.RelayInterface

@[expose] public section

/-! A feedback word can select a single clock. Its first bit is
clear, its odd positions are set and its only even mark is the
requested delay. The choice of the clock precedes the policy. -/
set_option autoImplicit false
namespace Replay.Host.Relay
open Lower Binary
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}
  {N m : X}

/-- From time m onwards the clock only uses its first two tracks.
The extra words in a replay continuation cannot affect its output. -/
theorem clockRows_of (ind : B.Induction) (h : R.Laws) (hm : m < N) (a : X) (f : Ticket X)
    (hf : ∀ w, let b := R.digit a R.ops.base
      (f w).side = b ∧ ∃ v, (∀ j, j < N → R.digit v j = B.move b a w j) ∧
        ∀ zs j, m ≤ j → j < N →
          (R.digit ((f w).out zs) j = true ↔
            clockLabel R m j [if b then v else w, if b then w else v])) :
    ClockRows R.digit R.exp N m f := by
  have hp (w : X) :
      let b := R.digit a R.ops.base
      let x := if b then B.move true a w else R.digit w
      let y := if b then R.digit w else B.move false a w
      (f w).side = b ∧ (∃ i, LowValue R m y i) ∧
        ∀ i, LowValue R m y i → ∀ zs j, m ≤ j → j < N →
          (R.digit ((f w).out zs) j = true ↔ (x m = true ↔ i ≤ j)) := by
    obtain ⟨side,v,answer,output⟩ := hf w
    refine ⟨side,?_⟩
    have eq (j : X) (_ : j < N) : R.digit w j = R.digit w j := rfl
    cases b : R.digit a R.ops.base with
    | false =>
      simp only [b,Bool.false_eq_true,↓reduceIte] at answer output ⊢
      obtain ⟨e,ht⟩ := test_clock ind h hm eq answer
      exact ⟨e,fun i hi zs j hj hn => (output zs j hj hn).trans (ht i hi [] j hj hn)⟩
    | true =>
      simp only [b,↓reduceIte] at answer output ⊢
      obtain ⟨e,ht⟩ := test_clock ind h hm answer eq
      exact ⟨e,fun i hi zs j hj hn => (output zs j hj hn).trans (ht i hi [] j hj hn)⟩
  cases b : R.digit a R.ops.base with
  | false =>
    have h0 := hp R.ops.base
    have h1 := hp (R.exp m)
    simp only [b,Bool.false_eq_true,↓reduceIte] at h0 h1
    refine Or.inl ⟨_,_,h0.1,h1.1,?_⟩
    obtain ⟨i,hi⟩ := h0.2.1
    have hs : LowValue R m (B.move false a (R.exp m)) i :=
      ⟨hi.1,fun j hj => (hi.2 j hj).trans (B.reply_prefix h a m j hj)⟩
    intro xs ys j h₁ h₂
    rw [h0.2.2 _ hi xs _ h₁ h₂,h1.2.2 _ hs ys _ h₁ h₂,B.zero,B.single]
    by_cases e : i ≤ j <;> simp [e]
  | true =>
    refine Or.inr ⟨id,fun i => B.move true a i m,?_,fun i _ => B.first_wrong h ind a m i⟩
    intro i hi
    have h' := hp i
    simp only [b,↓reduceIte] at h'
    exact ⟨h'.1,h'.2.2 i ⟨hi,fun _ _ => rfl⟩⟩

/-- Select a clock by a positive even mark. Its test itself includes
the delay guard, so future marks do not affect the answer. -/
def clockAt (R : Probe X) (j u x y : X) : Prop :=
  ∃ m, R.ops.base < m ∧ R.digit m R.ops.base = false ∧
    clockLabel R m j [x,y] ∧ R.digit u m = true

theorem clockAt_causal {j u x y v p q : X}
    (hu : ∀ i, i ≤ j → R.digit u i = R.digit v i)
    (hx : ∀ i, i ≤ j → R.digit x i = R.digit p i)
    (hy : ∀ i, i ≤ j → R.digit y i = R.digit q i) :
    clockAt R j u x y ↔ clockAt R j v p q := by
  have e : ∀ k i, i ≤ j → R.digit ([x,y].getD k R.ops.base) i =
      R.digit ([p,q].getD k R.ops.base) i := by
    rintro (_ | _ | k) i hi
    · exact hx i hi
    · exact hy i hi
    · rfl
  refine exists_congr fun m => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  rw [clock_causal m j [x,y] [p,q] e]
  exact and_congr_right fun h => by rw [hu m h.1]

theorem clockAt_form {V : Type} [Frame X V] {t u x y : V → X}
    (ht : B.Term t) (hu : B.Term u) (hx : B.Term x) (hy : B.Term y) :
    B.Form (fun z => clockAt R (t z) (u z) (x z) (y z)) := by
  simp only [clockAt,clockLabel,List.getD_cons_zero,List.getD_cons_succ,LowValue,
    ← not_lt,iff_iff_implies_and_implies]
  apply Form.ex
  apply Form.conj (.lt (.const _) .top)
  apply Form.conj (.bit false .top (.const _))
  have lhs := Form.bit true hx.lift .top
  have rhs : B.Form (fun z : X × V => ∃ i, (i < R.exp z.1 ∧
      ∀ j, j < z.1 → R.digit i j = R.digit (y z.2) j) ∧ ¬t z.2 < i) :=
    .ex (.conj (.conj (.lt .top (.power (.lift .top)))
      (.all (.imp (.lt .top (.lift (.lift .top)))
        (.same (.lift .top) (.lift (.lift (.lift hy))) .top .top))))
      (.neg (.lt (.lift (.lift ht)) .top)))
  exact .conj (.conj (.neg (.lt (.lift ht) .top))
    (.conj (.imp lhs rhs) (.imp rhs lhs))) (.bit true (.lift hu) .top)

theorem Issue.one {u : X} (iu : Issue R N u) (h : R.Laws)
    (hn : R.ops.next R.ops.base < N) : R.digit u (R.ops.next R.ops.base) = true := by
  apply iu _ hn
  have odd := (h.basic.parity R.ops.base).2
  rw [show R.ambient.ops.plus R.ops.base R.ops.base = R.ops.base from h.basic.add_zero _] at odd
  exact odd

/-- There is an issued word selecting exactly the requested clock,
even when the position of the mark is nonstandard. -/
theorem clock_word (ind : B.Induction) (h : R.Laws)
    (hm : R.ops.next R.ops.base < m) (hn : m < N) (even : R.digit m R.ops.base = false) :
    ∃ u, Issue R N u ∧ R.digit u R.ops.base = false ∧
      ∀ x y j, m ≤ j → j < N → (clockAt R j u x y ↔ clockLabel R m j [x,y]) := by
  let test := fun i => R.digit i R.ops.base = false → i = m
  obtain ⟨u,hu⟩ := B.word_of_form ind h test
    (fun hi => .imp (.bit false hi (.const _)) (.eq hi (.const m))) N
  have pos := lt_trans (current h _) hm
  have issue : Issue R N u := fun j hj odd => (hu j hj).mpr fun e => by
    rw [odd] at e
    contradiction
  refine ⟨u,issue,Bool.eq_false_iff.mpr ?_,?_⟩
  · exact fun bit => (ne_of_lt pos) ((hu _ (lt_trans pos hn)).mp bit (B.zero _))
  · intro x y j _ hj
    constructor
    · rintro ⟨l,_,le,clock,bit⟩
      have e := (hu _ (lt_of_le_of_lt clock.1 hj)).mp bit le
      exact e ▸ clock
    · exact fun clock => ⟨m,pos,even,clock,(hu _ hn).mpr fun _ => rfl⟩

end Replay.Host.Relay
