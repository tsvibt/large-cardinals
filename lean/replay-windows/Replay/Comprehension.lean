module
public import Replay.Extensional
public import Replay.Padding

@[expose] public section

/-! The announcement argument for comprehension. The payoff compilation
hypothesis is explicit. No prior comprehension for the predicate is used. -/
set_option autoImplicit false
open Filter
namespace Replay.Product.Family
open Upper
noncomputable section

variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}

structure Rich (G : Family d) : Prop extends G.Closed where
  succ : ∀ x i, G.num (.app 13 [x]) i = G.num x i + 1
  diag : ∀ a i, G.word (.app 14 [a]) i = fun j =>
    Lower.readBit ((G.pol a i).reply (fun k => decide (k.val = j.val))) (j.val+1)
  ones : ∀ i, G.word (.app 15 []) i = fun _ => true
  pred : ∀ x i, G.num (.app 16 [x]) i = G.num x i - 1

theorem rich (G : Family d) : Rich G.enrich := by
  refine ⟨G.enriched,?_,?_,?_,?_⟩
  · intro x i
    unfold num
    rw [extra_spec (k := 4)]
    rfl
  · intro a i
    unfold word
    rw [extra_spec (k := 5)]
    rfl
  · intro i
    unfold word
    rw [extra_spec (k := 6)]
    rfl
  · intro x i
    unfold num
    rw [extra_spec (k := 7)]
    rfl

def successor (x : G.Tick) : G.Tick := stamp G.num (.app 13 [rep x])

theorem successor_eq (h : Rich G) (x : G.Tick) :
    ∀ᶠ i in U, coord (successor x) i = coord x i + 1 := by
  apply (coord_stamp G.num (.app 13 [rep x])).mono
  exact fun i hi => hi.trans (h.succ _ i)

theorem successor_mem (h : Rich G) (hc : G.Cut I) (x : Subtype I) :
    I (successor x.val) := by
  obtain ⟨y,hy,hxy⟩ := hc.2.2.2.1 x.val x.property
  apply hc.2.2.1 _ _ hy
  apply loc_le.mpr
  exact ((successor_eq h _).and (loc_lt.mp hxy)).mono fun _ ⟨he,hl⟩ => he.symm ▸ hl

def nextTime (h : Rich G) (hc : G.Cut I) (x : Subtype I) : Subtype I :=
  ⟨_,successor_mem h hc x⟩

theorem next_lt (h : Rich G) (hc : G.Cut I) (x : Subtype I) :
    x < nextTime h hc x :=
  loc_lt.mpr ((successor_eq h _).mono fun _ hi => hi.symm ▸ Nat.lt_succ_self _)

def ask (x : Subtype I) : Domain I := embed I (.app 12 [rep x.val])

theorem ask_spec (h : Rich G) (hc : G.Cut I) (x j : Subtype I) :
    (ask x).val j = true ↔ j = x :=
  singleton_spec h.toClosed hc x j

def silent (I : G.Tick → Prop) : Domain I := embed I (.app 0 [])

theorem silent_spec (j : Subtype I) : (silent I).val j = false := by
  obtain ⟨i,he⟩ := (G.digit_eq (.app 0 []) j.val).exists
  apply he.symm.trans
  simp [word,eval,op,Lower.readBit,zero]

/-- Read the permanent policy on all canonical questions by a single
internal operation. The extra bit is available even at nonstandard times. -/
theorem diagonal_answers (h : Rich G) (hc : G.Cut I) (a : Name) :
    ∃ w : Domain I, ∀ x : Subtype I, w.val x = (respond a (ask x)).val (nextTime h hc x) := by
  refine ⟨embed I (.app 14 [a]),fun x => ?_⟩
  unfold ask
  rw [actual_reply h.toClosed hc]
  obtain ⟨i,hi,he,hx,hy⟩ := ((inside hc x).and ((successor_eq h x.val).and
    ((G.digit_eq (.app 14 [a]) x.val).and
     (G.digit_eq (answer a (.app 12 [rep x.val])) (successor x.val))))).exists
  apply hx.symm.trans
  apply Eq.trans _ hy
  rw [he,h.diag,h.toClosed.reply,h.toClosed.single]
  rw [Lower.readBit,dite_eq_left hi]
  rfl

def First (y : Domain I) (j : Subtype I) : Prop :=
  y.val j = true ∧ ∀ t, t < j → y.val t = false

theorem First.unique {y : Domain I} {i j : Subtype I} (hi : First y i) (hj : First y j) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact absurd (hi.1.symm.trans (hj.2 i h)) (by decide)
  · exact h
  · exact absurd (hj.1.symm.trans (hi.2 j h)) (by decide)

def Announce (next : Subtype I → Subtype I) (ψ : Subtype I → Prop) (x y : Domain I) : Prop :=
  ∀ j, First y j → (x.val (next j) = true ↔ ψ j)

theorem cannot_win_B (h : Rich G) (hc : G.Cut I) (ψ : Subtype I → Prop)
    (f : Domain I → Domain I) (hf : Causal false f) :
    ∃ x, Announce (nextTime h hc) ψ x (f x) := by
  classical
  let u := silent I
  by_cases e : ∃ j, First (f u) j
  · obtain ⟨j,hj⟩ := e
    by_cases hp : ψ j
    · let x := ask (nextTime h hc j)
      have he (l : Subtype I) (hl : l ≤ j) : (f u).val l = (f x).val l := by
        apply hf
        intro t ht
        have ht' : t ≤ l := ht.elim (fun e => e.le) And.right
        have hn := ne_of_lt (lt_of_le_of_lt (le_trans ht' hl) (next_lt h hc j))
        rw [show u.val t = false from silent_spec t]
        exact (Bool.eq_false_iff.mpr (fun a => hn ((ask_spec h hc _ _).mp a))).symm
      have hx : First (f x) j := ⟨(he j le_rfl).symm.trans hj.1,
        fun t ht => (he t ht.le).symm.trans (hj.2 t ht)⟩
      refine ⟨x,fun l hl => ?_⟩
      rw [hl.unique hx]
      exact iff_of_true ((ask_spec h hc _ _).mpr rfl) hp
    · refine ⟨u,fun l hl => ?_⟩
      rw [hl.unique hj]
      simp [u,silent_spec,hp]
  · exact ⟨u,fun j hj => (e ⟨j,hj⟩).elim⟩

def Compiles (h : Rich G) (hc : G.Cut I) (ψ : Subtype I → Prop) : Prop :=
  ∃ p : Name, ∀ x y : Domain I, Game p x y ↔ Announce (nextTime h hc) ψ x y

theorem comprehension (h : Rich G) (hc : G.Cut I)
    (det : ∀ p, ∃ a, Won (I := I) p (G.side a) (respond a))
    (ψ : Subtype I → Prop) (hp : Compiles h hc ψ) :
    ∃ w : Domain I, ∀ j, w.val j = true ↔ ψ j := by
  obtain ⟨p,he⟩ := hp
  obtain ⟨a,hf,ha⟩ := det p
  cases e : G.side a with
  | false =>
    rw [e] at hf
    obtain ⟨w,hw⟩ := cannot_win_B h hc ψ _ hf
    have hneg := ha w
    rw [e] at hneg
    exact absurd (hneg.mp ((he _ _).mpr hw)) (by decide)
  | true =>
    obtain ⟨w,hw⟩ := diagonal_answers h hc a
    refine ⟨w,fun j => ?_⟩
    have hj := (ha (ask j)).mpr e
    rw [ite_eq_left e] at hj
    rw [hw]
    apply (he _ _).mp hj
    exact ⟨(ask_spec h hc _ _).mpr rfl,fun l hl =>
      Bool.eq_false_iff.mpr fun eq => (ne_of_lt hl) ((ask_spec h hc _ _).mp eq)⟩

def Interpreted (G : Family d) (h : Rich G) : Prop :=
  ∃ I : G.Tick → Prop, ∃ hc : G.Cut I,
    (∀ p, ∃ a, Won (I := I) p (G.side a) (respond a)) ∧
    ∀ ψ, Compiles h hc ψ → ∃ w : Domain I, ∀ j, w.val j = true ↔ ψ j

theorem lower (hq : Q) (d : ℕ) :
    ∃ N : ℕ → ℕ, (∀ i, i+1 < N i ∧ q d (i+1) (N i)) ∧
      ∀ extra, let G : Family d := ⟨N,extra⟩
        G.enrich.Interpreted (rich G) := by
  obtain ⟨N,hn,ht⟩ := extensional_lower (diagonal_Q.mp hq d)
  refine ⟨N,hn,fun extra => ?_⟩
  obtain ⟨I,hc,_,hd⟩ := ht extra
  exact ⟨I,hc,hd,comprehension (rich _) hc hd⟩

end
end Replay.Product.Family
