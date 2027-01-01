module
public import Replay.RelayInterface

@[expose] public section

/-! Fair play from a feedback verdict. The initial ticket remains in
the book at every stage. Its forced odd bits let us submit a chosen
word by playing that ticket. In particular we can submit a clock
after servicing each request. -/
set_option autoImplicit false
namespace Replay.Host.Relay
open Lower

variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}
  {N K k : X} {L : Launch X X X} {win : Verdict X X} {s : Ledger X X}
  {h : R.Laws} {f g : Ticket X}

/-- The remaining budget and current time are above every standard
numeral. The distinguished initial ticket g is still available. -/
private structure Live (h : R.Laws) (g : Ticket X) (win : Verdict X X) (s : Ledger X X) :
    Prop where
  alive : Alive h.fuel win s
  large : h.fuel.Large s.time
  kept : s.book g

private theorem Live.push (hs : Live h g win s) {b : X} {r : Row X} {S : List (Job X)}
    (hk : h.fuel.Large k) (hb : Inspect R.digit N s b) (hw : win k (s.push f r S b)) :
    Live h g win (s.push f r S b) :=
  ⟨⟨k,hk,hw⟩,fun i => lt_trans (hs.large i) hb.1,Or.inr hs.kept⟩

private theorem Live.play (hs : Live h g win s) (u : Moves L R N win)
    (hf : s.book f) (w : X) :
    ∃ xs S A b, Inspect R.digit N s b ∧
      Live h g win (s.push (L ((f w).out xs) A) ⟨(f w).side,(f w).out xs⟩ S b) := by
  let : Nonempty X := ⟨R.ops.base⟩
  obtain ⟨_,hk,hw⟩ := hs.alive
  obtain ⟨l,rfl,hl⟩ := hk.spend
  obtain ⟨xs,S,_,A,b,hb,ht⟩ := ((u l s hw).1 f hf w).finish
  exact ⟨xs,S,A,b,hb,hs.push hl hb ht⟩

private theorem Live.tick (hs : Live h g win s) (u : Moves L R N win) :
    ∃ t, Inspect R.digit N s t.time ∧ Live h g win t ∧
      Advance R.digit s.showView t.showView := by
  obtain ⟨_,_,_,_,hb,ht⟩ := hs.play u hs.kept R.ops.base
  exact ⟨_,hb,ht,hb.advance _ _ _⟩

private theorem Live.inside (hs : Live h g win s) (u : Moves L R N win) : s.time < N := by
  obtain ⟨_,hb,_⟩ := hs.tick u
  exact lt_of_lt_of_le hb.1 hb.2.1

/-- Use the same ticket twice, then inspect both rows on consecutive windows. -/
private theorem Live.paired (hs : Live h g win s) (u : Moves L R N win)
    (hf : s.book f) (w v : X) :
    ∃ (xs ys : List X) (a b c : X),
      s.time < a ∧ a < b ∧ b < c ∧ c ≤ N ∧
      (Flash R.digit ((f w).out xs) a b ↔ (f w).side = true) ∧
      (Flash R.digit ((f v).out ys) a b ↔ (f v).side = true) ∧
      (Flash R.digit ((f v).out ys) b c ↔ (f v).side = true) := by
  obtain ⟨xs,_,_,_,h₁,ht⟩ := hs.play u hf w
  obtain ⟨ys,_,_,_,h₂,hv⟩ := ht.play u (f := f) (Or.inr hf) v
  obtain ⟨r,hb,hr,ha⟩ := hv.tick u
  obtain ⟨q,hc,_⟩ := hr.tick u
  exact ⟨xs,ys,_,r.time,q.time,lt_trans h₁.1 h₂.1,hb.1,hc.1,hc.2.1,
    hb.2.2 _ (Or.inr (Or.inl rfl)),hb.2.2 _ (Or.inl rfl),
    hc.2.2 _ (ha.rows _ (Or.inl rfl))⟩

/-- A clock issued at m remains useful after time m. The first failing
address would make two successive hits inconsistent with their order. -/
private theorem Live.clock_reach (hs : Live h g win s) (u : Moves L R N win)
    (hf : s.book f) {m : X} (hm : m ≤ s.time) (rows : ClockRows R.digit R.exp N m f)
    (i : X) (hi : i < R.exp m) :
    ∃ t, Live h g win t ∧ Advance R.digit s.showView t.showView ∧ i ≤ t.time := by
  rcases rows with ⟨v,w,hv,hw,hn⟩|⟨word,ans,hout,hmin⟩
  · obtain ⟨xs,ys,a,b,c,ha,hb,hc,hd,hx,hy,_⟩ := hs.paired u hf v w
    rcases hn xs ys a (hm.trans ha.le) (lt_of_lt_of_le (lt_trans hb hc) hd) with h|h
    · exact absurd (hx.mp ⟨a,le_rfl,hb,h⟩) (by simp [hv])
    · exact absurd (hy.mp ⟨a,le_rfl,hb,h⟩) (by simp [hw])
  have yes : ans i = true := by
    by_contra hn
    obtain ⟨l,hle,hno,hgood⟩ := hmin i hi hn
    have hl := lt_of_le_of_lt hle hi
    by_cases h₀ : l = h.fuel.base
    · obtain ⟨xs,_,_,_,_,ha,_,hc,hd,hx,_⟩ := hs.paired u hf (word l) (word l)
      obtain ⟨j,hj,hb,hit⟩ := hx.mpr (hout l hl).1
      apply hno
      exact ((hout l hl).2 xs j (le_trans (hm.trans ha.le) hj)
        (lt_of_lt_of_le (lt_trans hb hc) hd) |>.mp hit).mpr (h₀ ▸ h.fuel.least j)
    obtain ⟨v,hv⟩ := h.fuel.prev l (lt_of_le_of_ne (h.fuel.least l) (Ne.symm h₀))
    have hv' := (h.fuel.step _ _).mp hv.le
    have hvE := lt_trans hv' hl
    obtain ⟨xs,ys,a,b,c,ha,hb,hc,hd,hx,_,hy⟩ := hs.paired u hf (word v) (word l)
    obtain ⟨j,hj,hjb,hf⟩ := hx.mpr (hout v hvE).1
    obtain ⟨z,hz,hzc,hg⟩ := hy.mpr (hout l hl).1
    have hvj := ((hout v hvE).2 xs j (le_trans (hm.trans ha.le) hj)
      (lt_of_lt_of_le (lt_trans hjb hc) hd) |>.mp hf).mp (hgood _ hv')
    have hvz := lt_of_le_of_lt hvj (lt_of_lt_of_le hjb hz)
    apply hno
    apply ((hout l hl).2 ys z (le_trans (hm.trans (lt_trans ha hb).le) hz)
      (lt_of_lt_of_le hzc hd) |>.mp hg).mpr
    exact hv ▸ (h.fuel.step v z).mpr hvz
  obtain ⟨xs,_,_,_,hb,hv⟩ := hs.play u hf (word i)
  obtain ⟨t,ht,hk',ha⟩ := hv.tick u
  obtain ⟨j,hj,hjt,hb'⟩ := (ht.2.2 _ (Or.inl rfl)).mpr (hout i hi).1
  have hij := ((hout i hi).2 xs j (le_trans (hm.trans hb.1.le) hj)
    (lt_of_lt_of_le hjt ht.2.1) |>.mp hb').mp yes
  exact ⟨t,hk',(hb.advance _ _ _).trans ha,le_trans hij hjt.le⟩

private theorem Live.respond_to (hs : Live h g win s) {J : Job X} (z : X)
    (hk : h.fuel.Large k) (ht : Tail J.left J [] (Next L R N win k s)) :
    ∃ t, Live h g win t ∧ Advance R.digit s.showView t.showView ∧ Respond J z t.showView := by
  let : Nonempty X := ⟨R.ops.base⟩
  unfold Respond
  cases he : J.left with
  | zero =>
    rw [he,Tail] at ht
    obtain ⟨_,b,hb,hw⟩ := ht
    exact ⟨_,hs.push hk hb hw,hb.advance _ _ _,Or.inl rfl⟩
  | succ l =>
    rw [he,Tail] at ht
    have sub (w : X) (hw : Tail l (J.next w) [J] (Next L R N win k s)) :
        ∃ t, Live h g win t ∧ Advance R.digit s.showView t.showView ∧ t.showView.front (J.next w) := by
      have eq : (J.next w).left = l := by simp [Job.next,he]
      rw [← eq] at hw
      obtain ⟨r,S,⟨_,b,hb,hw'⟩,h⟩ := reveal hw
      refine ⟨_,hs.push hk hb hw',hb.advance _ _ _,?_⟩
      rcases h with h|⟨hl,hr⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr (.inr ⟨hl,Or.inl hr⟩)
    simp only [Nat.succ_ne_zero,↓reduceIte]
    split at ht <;> rename_i h
    · obtain ⟨w,hw⟩ := ht
      obtain ⟨t,hk,hb,hf⟩ := sub w hw
      exact ⟨t,hk,hb,by rw [ite_eq_left h]; exact ⟨w,hf⟩⟩
    · obtain ⟨t,hk,hb,hf⟩ := sub z (ht z)
      exact ⟨t,hk,hb,by rw [ite_eq_right h]; exact hf⟩

/-- At a terminal job already represented by a marked row,
any tick preserves its mark. -/
private theorem Live.resume (hs : Live h g win s) (u : Moves L R N win)
    (J : Job X) (z : X) :
    ∃ t, Live h g win t ∧ Advance R.digit s.showView t.showView ∧
      (s.showView.front J → Respond J z t.showView) := by
  obtain ⟨_,hk,hw⟩ := hs.alive
  obtain ⟨l,rfl,hl⟩ := hk.spend
  by_cases hj : Tail J.left J [] (Next L R N win l s)
  · obtain ⟨t,ht,ha,hr⟩ := hs.respond_to z hl hj
    exact ⟨t,ht,ha,fun _ => hr⟩
  obtain ⟨t,_,ht,ha⟩ := hs.tick u
  refine ⟨t,ht,ha,?_⟩
  rintro (hS|⟨f,hf,w,he⟩|⟨he,hr⟩)
  · exact (hj ((u l s hw).2 J hS)).elim
  · apply False.elim
    apply hj
    rw [← he]
    exact (u l s hw).1 f hf w
  · rw [Respond,ite_eq_left he]
    exact ha.rows _ hr

variable {a : X}

/-- Every pair of consecutive host numbers contains a number of each parity. -/
private theorem parity (h : R.Laws) (ind : B.Induction) (x : X) (b : Bool) :
    ∃ y, x ≤ y ∧ y ≤ R.ops.next x ∧ R.digit y R.ops.base = b := by
  obtain ⟨c,z,rfl⟩ := Binary.Low.split ind h x
  by_cases e : c = b
  · exact ⟨_,le_rfl,(Binary.current h _).le,(Binary.Low.head h _ _).trans e⟩
  refine ⟨_,(Binary.current h _).le,le_rfl,?_⟩
  cases c <;> cases b
  · contradiction
  · exact (h.basic.parity z).2
  · change R.digit (R.ops.next (R.ops.next (Binary.Low.dbl R z))) R.ops.base = false
    rw [← Binary.Low.dbl_next ind h]
    exact (h.basic.parity _).1
  · contradiction

/-- An odd index in two successive windows forces the initial ticket
to take the side that copies an issued word. -/
private theorem Live.seed_side (hs : Live h (L R.ops.base a) win s) (u : Moves L R N win)
    (ind : B.Induction) (ctrl : Control L R N) : R.digit a R.ops.base = true := by
  obtain ⟨_,ys,b,c,d,_,hbc,hcd,hd,_,hy,hy'⟩ := hs.paired u hs.kept R.ops.base R.ops.base
  obtain ⟨j,hb,hj,odd⟩ := parity h ind b true
  have jle := hj.trans ((h.basic.next_le _ _).mpr hbc)
  have jd := lt_of_le_of_lt jle hcd
  have hit := ctrl.forced a R.ops.base ys j (jd.trans_le hd) odd
  rw [← ctrl.side a R.ops.base]
  rcases lt_or_ge j c with lt|ge
  · exact hy.mp ⟨j,hb,lt,hit⟩
  · exact hy'.mp ⟨j,ge,jd,hit⟩

private theorem Live.submit (hs : Live h (L R.ops.base a) win s) (u : Moves L R N win)
    (ctrl : Control L R N) (ha : R.digit a R.ops.base = true) {w : X} (hw : Issue R N w) :
    ∃ t A, Live h (L R.ops.base a) win t ∧ Advance R.digit s.showView t.showView ∧
      t.book (L w A) := by
  obtain ⟨xs,S,A,b,hb,ht⟩ := hs.play u hs.kept w
  refine ⟨_,A,ht,hb.advance _ _ _,Or.inl ?_⟩
  exact congrFun (ctrl.agree _ _ (ctrl.copy a ha w hw xs)).symm A

private theorem Live.service (hs : Live h (L R.ops.base a) win s) (u : Moves L R N win)
    (ctrl : Control L R N) (ha : R.digit a R.ops.base = true)
    (q : Request {w // Issue R N w} X X) :
    ∃ t, Live h (L R.ops.base a) win t ∧ Advance R.digit s.showView t.showView ∧
      Serve (issued L R N) s.showView q t.showView := by
  rcases q with w|⟨p,z⟩
  · obtain ⟨t,A,ht,hb,f⟩ := hs.submit u ctrl ha w.property
    exact ⟨t,ht,hb,A,fun v => Or.inr (.inl ⟨_,f,v,rfl⟩)⟩
  · exact hs.resume u (Lower.resume (issued L R N) p) z

private def Continuing (h : R.Laws) (g : Ticket X) (win : Verdict X X) (v : View X X) :=
  ∃ s, s.showView = v ∧ Live h g win s

/-- Service the request first. Round the new time up to an even index
m. There is still room for m because the seed can be played again.
Issuing the clock advances the ledger at least to m. -/
private theorem extendible (h : R.Laws) (ind : B.Induction) (u : Moves L R N win)
    (ctrl : Control L R N) (ha : R.digit a R.ops.base = true) :
    Extendible (issued L R N) R.digit R.exp (Continuing h (L R.ops.base a) win) := by
  rintro _ ⟨s,rfl,hs⟩ q
  obtain ⟨t,ht,st,hq⟩ := hs.service u ctrl ha q
  obtain ⟨m,tm,mt,even⟩ := parity h ind t.time false
  have mN : m < N := by
    obtain ⟨v,hv,live,_⟩ := ht.tick u
    exact (mt.trans ((h.basic.next_le _ _).mpr hv.1)).trans_lt (live.inside u)
  obtain ⟨w,hw,clock⟩ := ctrl.clock m (lt_of_lt_of_le (ht.large 1) tm) mN even
  obtain ⟨v,A,hv,tv,book⟩ := ht.submit u ctrl ha hw
  have mv : m ≤ v.time := mt.trans ((h.basic.next_le _ _).mpr tv.lt)
  have goal : R.exp s.time < R.exp m := B.exp_strict h (lt_of_lt_of_le st.lt tm)
  obtain ⟨r,hr,vr,grow⟩ := hv.clock_reach u book mv (clock A) _ goal
  exact ⟨r.showView,⟨r,rfl,hr⟩,st.trans (tv.trans vr),grow,hq.later (tv.trans vr)⟩

/-- A feedback win with above-standard budget provides a single
exponentially closed cut on which every issued program is determined. -/
theorem common_cut [Countable X] (h : R.Laws) (ind : Arith.Scheme B)
    (big : h.fuel.Large K) (ctrl : Control L R N) (ready : Ready L R N K) :
    ∃ I : X → Prop, I K ∧ (∀ x, I x → x < N) ∧
      (∀ x y, I x → y ≤ x → I y) ∧ (∀ x, I x → ∃ y, I y ∧ x < y) ∧
      (∀ x, I x → I (R.exp x)) ∧ DeterminedOn (issued L R N) R.digit I := by
  obtain ⟨win,u,a,hw⟩ := ready
  let : Nonempty X := ⟨R.ops.base⟩
  let : Nonempty {w // Issue R N w} := ⟨⟨_,ctrl.forced a R.ops.base []⟩⟩
  let g := L R.ops.base a
  have init : Live h g win (seed K g) := ⟨⟨K,big,hw⟩,big,rfl⟩
  have ha := init.seed_side u ind.induction ctrl
  refine Lower.common_cut (extendible h ind.induction u ctrl ha)
    (show Continuing h g win (seed K g).showView from ⟨_,rfl,init⟩) h.mono N ?_
  rintro _ ⟨s,rfl,hs⟩
  exact (hs.inside u).le

end Replay.Host.Relay
