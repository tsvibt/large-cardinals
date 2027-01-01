module
public import Replay.Limit

@[expose] public section

/-! Transfer an infinite winning prescription to finite horizons.
A family is indexed by the horizon, not by a coherent restriction system. -/
set_option autoImplicit false
open Filter
namespace Replay.Upper
noncomputable section

abbrev Jobs := (n : ℕ) → Job (Word n)
abbrev Books := (n : ℕ) → Ticket (Word n)
abbrev Rows := (n : ℕ) → Row (Word n)

def Event (J : Jobs) (zs : List Words) : Prop :=
  Recurs (lim fun n => (J n).out (atN zs n))

def Good (J : Jobs) : Prop :=
  ∃ (l : ℕ) (t a : Bool),
    (∀ n, (J n).left = l ∧ (J n).turn = t ∧ (J n).side = a) ∧
    Holds l t a (Event J)

def Ready (f : Books) : Prop := ∀ w : Words, Good (fun n => f n (w n))

theorem ready {d : ℕ} (det : Det d) (P : Tables d) :
    ∃ p : Strategy, Ready (fun n => register (P n) (p.restrict n)) := by
  obtain ⟨p,hp⟩ := det (tableLim P)
  refine ⟨p, fun w => ⟨d,true,p.side, fun _ => ⟨rfl,rfl,rfl⟩, ?_⟩⟩
  let v : Words := fun n => (p.restrict n).reply (w n)
  have H (x y : Words) : Alt d true
      (fun zs : List Words => Recurs (lim fun n => output (P n) (x n) (y n) (atN zs n))) ↔
      payoff (tableLim P) (lim x) (lim y) :=
    alt_map onto _ _ _ (fun zs => Recurs (readTable (tableLim P) (lim x) (lim y) zs))
      (fun zs => by rw [output_lim])
  have hv : lim v = p.reply (lim w) := reply_lim p w
  have hw := hp (lim w)
  rw [← hv] at hw
  unfold Holds Event
  cases e : p.side
  · simp only [register, Strategy.restrict, e, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    exact (H w v).trans hw
  · simp only [register, Strategy.restrict, e, ↓reduceIte] at hw ⊢
    exact (H v w).trans hw

def Signal (r : Rows) := lim (fun n => (r n).word)

def Correct (r : Rows) : Prop := ∃ a : Bool, (∀ n, (r n).side = a) ∧ (Recurs (Signal r) ↔ a = true)

def Settled (m : ℕ) (r : Rows) : Prop :=
  Correct r ∧ ((r 0).side = false → ∀ j, m ≤ j → Signal r j = false)

abbrev Goals := (n : ℕ) → Post (Word n)

theorem tail {K : Goals}
    (finish : ∀ (r : Rows) (S : List Jobs), Correct r → (∀ J ∈ S, Good J) →
      ∀ᶠ n in U, K n (r n) (atN S n))
    (J : Jobs) (S : List Jobs) (hj : Good J) (hs : ∀ I ∈ S, Good I) :
    ∀ᶠ n in U, Tail (J n).left (J n) (atN S n) (K n) := by
  obtain ⟨l,t,a,he,h⟩ := hj
  induction l generalizing J S t with
  | zero =>
    have hc : Correct (fun n => (J n).row) :=
      ⟨a,fun n => (he n).2.2, h⟩
    apply (finish _ S hc hs).mono
    intro n hn
    rw [(he n).1, Tail]
    exact hn
  | succ l ih =>
    have hs' : ∀ I ∈ J :: S, Good I := by
      rw [List.forall_mem_cons]
      exact ⟨⟨_,_,_,he,h⟩,hs⟩
    let next := fun (z : Words) n => (J n).next (z n)
    have hn (z : Words) (hz : Holds l (!t) a (fun zs => Event J (z :: zs))) :
        ∀ᶠ n in U, Tail l ((J n).next (z n)) (J n :: atN S n) (K n) := by
      have e (n) : (next z n).left = l ∧ (next z n).turn = !t ∧ (next z n).side = a := by
        simp [next,Job.next,(he n).1,(he n).2.1,(he n).2.2]
      apply (ih (next z) (J :: S) hs' (!t) e hz).mono
      intro n hh
      rw [(e n).1] at hh
      exact hh
    rw [holds_step] at h
    split at h <;> rename_i ht
    · obtain ⟨z,hz⟩ := h
      apply (hn z hz).mono
      intro n hh
      rw [(he n).1, Tail, (he n).2.1, (he n).2.2, ite_eq_left ht]
      exact ⟨z n,hh⟩
    · have all : ∀ᶠ n in U, ∀ z,
          Tail l ((J n).next z) (J n :: atN S n) (K n) :=
        combine zero fun z => hn z (h z)
      apply all.mono
      intro n hh
      rw [(he n).1, Tail, (he n).2.1, (he n).2.2, ite_eq_right ht]
      exact hh

theorem play {K : Goals}
    (finish : ∀ (r : Rows) (S : List Jobs), Correct r → (∀ J ∈ S, Good J) →
      ∀ᶠ n in U, K n (r n) (atN S n))
    (B : List Books) (S : List Jobs) (hb : ∀ f ∈ B, Ready f) (hs : ∀ I ∈ S, Good I) :
    ∀ᶠ n in U, Play (atN B n) (atN S n) (K n) := by
  have hB : ∀ᶠ n in U, ∀ f ∈ B, ∀ w,
      Tail (f n w).left (f n w) (atN S n) (K n) :=
    finiteList B fun f hf => combine zero fun w =>
      tail finish _ S (hb f hf w) hs
  have hS : ∀ᶠ n in U, ∀ J ∈ S, Tail (J n).left (J n) (atN S n) (K n) :=
    finiteList S fun J hJ => tail finish J S (hs J hJ) hs
  apply (hB.and hS).mono
  rintro n ⟨h1,h2⟩
  simpa only [Play,atN,List.forall_mem_map] using And.intro h1 h2


theorem settles (r : Rows) (h : Correct r) : ∃ b, ∀ c, b ≤ c → Settled c r := by
  by_cases hl : (r 0).side = false
  · obtain ⟨a,ha,hr⟩ := h
    have hn : ¬ Recurs (Signal r) := by
      intro ht
      rw [ha,hr.mp ht] at hl
      contradiction
    obtain ⟨b,hb⟩ := not_forall.mp hn
    refine ⟨b,fun c hc => ⟨⟨a,ha,hr⟩,fun _ j hj => ?_⟩⟩
    exact Bool.eq_false_iff.mpr fun ho => hb ⟨j,Nat.le_trans hc hj,ho⟩
  · exact ⟨0,fun _ _ => ⟨h,fun e => (hl e).elim⟩⟩

theorem one_window {m : ℕ} (r : Rows) (hr : Settled m r) :
    ∃ b, ∀ c, b ≤ c → ∀ᶠ n in U, Hit (r n).word m c ↔ (r n).side = true := by
  obtain ⟨⟨a,ha,h⟩,hq⟩ := hr
  cases a
  · refine ⟨0,fun c _ => ?_⟩
    have hbits : ∀ᶠ n in U, ∀ j : Fin c,
        bit (fun i => (r i).word) j.val n = Signal r j.val :=
      eventually_all.mpr fun _ => agrees _
    apply hbits.mono
    intro n hn
    rw [ha]
    constructor
    · rintro ⟨j,hm,hc,hj⟩
      have h0 := (hn ⟨j.val,hc⟩).trans (hq (ha 0) j.val hm)
      simp [bit,j.isLt,hj] at h0
    · intro e
      contradiction
  · obtain ⟨j,hj,hbit⟩ := h.mpr rfl m
    refine ⟨j+1,fun c hc => ?_⟩
    apply ((large j).and (agrees (bit (fun i => (r i).word) j))).mono
    rintro n ⟨hn,he⟩
    refine ⟨fun _ => ha n,fun _ => ⟨⟨j,hn⟩,hj,hc,?_⟩⟩
    simpa [bit,hn] using he.trans hbit

theorem windows (m : ℕ) (R : List Rows) (hr : ∀ r ∈ R, Settled m r) :
    ∃ b, ∀ c, b ≤ c → (∀ r ∈ R, Settled c r) ∧ ∀ᶠ n in U, Check (atN R n) m c := by
  induction R with
  | nil =>
    refine ⟨m+1,fun c hc => ⟨by simp, (large c).mono fun n hn => ?_⟩⟩
    exact ⟨hc,Nat.le_of_lt hn,by simp [atN]⟩
  | cons r R ih =>
    rw [List.forall_mem_cons] at hr
    obtain ⟨b,hb⟩ := ih hr.2
    obtain ⟨b',hb'⟩ := one_window r hr.1
    obtain ⟨b'',hb''⟩ := settles r hr.1.1
    refine ⟨max (max b b') b'',fun c hc => ?_⟩
    obtain ⟨hs,hch⟩ := hb c (by omega)
    rw [List.forall_mem_cons]
    refine ⟨⟨hb'' c (by omega),hs⟩,?_⟩
    apply (hch.and (hb' c (by omega))).mono
    rintro n ⟨⟨hm,hn,ht⟩,h⟩
    exact ⟨hm,hn,List.forall_mem_cons.mpr ⟨h,ht⟩⟩

/-- No monotonicity or coherence assumption on the sequence of tables.
At a Keeper move choose one stream, then restrict it. At a Challenger move
the family is arbitrary. Earlier word witnesses stay fixed across replays. -/
theorem uniform {d : ℕ} (det : Det d) (k m : ℕ)
    (B : List Books) (S : List Jobs) (R : List Rows) (hb : ∀ f ∈ B, Ready f)
    (hs : ∀ J ∈ S, Good J) (hr : ∀ r ∈ R, Settled m r) :
    ∀ᶠ n in U, Win d k m (atN B n) (atN S n) (atN R n) := by
  induction k generalizing m B S R with
  | zero => simp [Win]
  | succ k ih =>
    simp only [Win]
    apply combine (blank d)
    intro P
    obtain ⟨p,hp⟩ := ready det P
    let B' : List Books := (fun n => register (P n) (p.restrict n)) :: B
    have hb' : ∀ f ∈ B', Ready f := List.forall_mem_cons.mpr ⟨hp,hb⟩
    let K : Goals := fun n r S' => ∃ c, Check (atN R n) m c ∧
      Win d k c (atN B' n) S' (r :: atN R n)
    have finish (r : Rows) (S' : List Jobs) (hc : Correct r) (hs' : ∀ J ∈ S', Good J) :
        ∀ᶠ n in U, K n (r n) (atN S' n) := by
      obtain ⟨b,hb⟩ := windows m R hr
      obtain ⟨a,ha⟩ := settles r hc
      let c := max a b
      obtain ⟨hR,hwin⟩ := hb c (Nat.le_max_right _ _)
      have hall : ∀ r' ∈ r :: R, Settled c r' :=
        List.forall_mem_cons.mpr ⟨ha c (Nat.le_max_left _ _),hR⟩
      apply (hwin.and (ih c B' S' (r :: R) hb' hs' hall)).mono
      exact fun _ h => ⟨c,h⟩
    exact (play (K := K) finish B' S hb' hs).mono fun n h => ⟨p.restrict n,h⟩

end
end Replay.Upper

namespace Replay
open Upper

theorem horizons {d : ℕ} (det : Det d) (k : ℕ) :
    ∀ᶠ n in U, q d k n ∧ RWin d k n :=
  (uniform det k k [] [] [] (by simp) (by simp) (by simp)).mono
    fun _ h => ⟨h,RWin_of_q h⟩

theorem fixed_upper {d : ℕ} (det : Det d) : Qd d ∧ RWd d := by
  constructor <;> intro k _
  · obtain ⟨n,hn,hq,_⟩ := ((large k).and (horizons det k)).exists
    exact ⟨n,hn,hq⟩
  · obtain ⟨n,hn,_,hr⟩ := ((large k).and (horizons det k)).exists
    exact ⟨n,hn,hr⟩

theorem Q_of_PD (pd : PD) : Q :=
  fun k hk => (fixed_upper (det_of_PD pd k)).1 k hk

theorem RW_of_PD (pd : PD) : RW := RW_of_Q (Q_of_PD pd)

end Replay
