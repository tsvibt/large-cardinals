module
public import Replay.Fair
public import Replay.Clock

@[expose] public section

/-! Register and replay at a possibly nonstandard budget.

Only the new word tail is traversed by external finite recursion. The old
book, saves and rows are predicates, with no bound on their external size.
A host can supply these predicates by decoding an internally finite record.
Only the forward direction of the one-round minimax equation is required.

The clock argument uses a least failure for one particular binary test
on encoded addresses. No induction over arbitrary external predicates on
the host order is assumed. -/
set_option autoImplicit false
namespace Replay.Host
open Lower

variable {X W P A : Type} [LinearOrder X]

/-- Data on the host budget, sufficient to subtract one while staying
above every standard numeral. -/
structure Fuel (X : Type) [LinearOrder X] where
  base : X
  next : X → X
  least : ∀ x, base ≤ x
  step : ∀ x y, next x ≤ y ↔ x < y
  prev : ∀ x, base < x → ∃ y, next y = x

def Fuel.numeral (f : Fuel X) : ℕ → X
  | 0 => f.base
  | i+1 => f.next (f.numeral i)

def Fuel.Large (f : Fuel X) (k : X) : Prop := ∀ i, f.numeral i < k

theorem Fuel.Large.spend {f : Fuel X} {k : X} (h : f.Large k) :
    ∃ l, f.next l = k ∧ f.Large l := by
  obtain ⟨l,rfl⟩ := f.prev k (h 0)
  exact ⟨l,rfl,fun i => lt_of_not_ge fun he => not_le_of_gt (h (i+1))
    ((f.step _ _).mpr (lt_of_le_of_lt he ((f.step _ _).mp le_rfl)))⟩

/-- Distinct occurrences can have the same decoded values. Membership
here means that some such occurrence exists. -/
structure Ledger (X W : Type) where
  time : X
  book : Ticket W → Prop
  saved : Job W → Prop
  rows : Row W → Prop

def start (K : X) : Ledger X W := ⟨K,fun _ => False,fun _ => False,fun _ => False⟩

def Ledger.showView (s : Ledger X W) : View X W where
  cut := s.time
  front J := s.saved J ∨ (∃ g, s.book g ∧ ∃ w, g w = J) ∨ (J.left = 0 ∧ s.rows J.row)
  marked := s.rows

def Ledger.push (s : Ledger X W) (f : Ticket W) (r : Row W) (S : List (Job W))
    (b : X) : Ledger X W :=
  ⟨b,fun g => g = f ∨ s.book g,fun J => J ∈ S ∨ s.saved J,fun v => v = r ∨ s.rows v⟩

abbrev Verdict (X W : Type) := X → Ledger X W → Prop

variable {L : Launch P A W} {bit : W → X → Bool} {E : X → X} {N K : X}
  {s : Ledger X W} {f : Ticket W} {win : Verdict X W} {k : X} {fuel : Fuel X}

def Inspect (bit : W → X → Bool) (N : X) (s : Ledger X W) (b : X) :=
  s.time < b ∧ b ≤ N ∧ ∀ r, s.rows r → (Flash bit r.word s.time b ↔ r.side = true)

theorem Inspect.advance {b : X} (h : Inspect bit N s b)
    (f : Ticket W) (r : Row W) (S : List (Job W)) :
    Advance bit s.showView (s.push f r S b).showView := by
  refine ⟨h.1,?_,fun _ hv => Or.inr hv,h.2.2⟩
  rintro J (hj|⟨g,hg,w,he⟩|⟨hl,hr⟩)
  · exact Or.inl (Or.inr hj)
  · exact Or.inr (.inl ⟨g,Or.inr hg,w,he⟩)
  · exact Or.inr (.inr ⟨hl,Or.inr hr⟩)

def Continue (bit : W → X → Bool) (N : X) (win : Verdict X W)
    (k : X) (s : Ledger X W) (f : Ticket W) : Post W :=
  fun r S => ∃ b, Inspect bit N s b ∧ win k (s.push f r S b)

/-- The temporary list contains only saves from this play. All old
boundaries are available through s.saved and are retained by push. -/
def Accepted (bit : W → X → Bool) (N : X) (win : Verdict X W)
    (k : X) (s : Ledger X W) (f : Ticket W) : Prop :=
  let C := Continue bit N win k s f
  (∀ g, g = f ∨ s.book g → ∀ w, Tail (g w).left (g w) [] C) ∧
    ∀ J, s.saved J → Tail J.left J [] C

def Unfolds (L : Launch P A W) (bit : W → X → Bool) (N : X) (fuel : Fuel X)
    (win : Verdict X W) : Prop :=
  ∀ k s, win (fuel.next k) s → ∀ p, ∃ a, Accepted bit N win k s (L p a)

/-- Either the two B-side rows are complementary past m, or A's
address i produces the comparison between a fixed answer and i ≤ j.
This delayed clock uses the zero-based position j itself. The least-failure
clause concerns the single address response and no external set. -/
def ClockRows (bit : W → X → Bool) (E : X → X) (N m : X) (f : Ticket W) : Prop :=
  (∃ u v, (f u).side = false ∧ (f v).side = false ∧
    ∀ xs ys j, m ≤ j → j < N →
      bit ((f u).out xs) j = true ∨ bit ((f v).out ys) j = true) ∨
  (∃ (word : X → W) (ans : X → Bool),
    (∀ i, i < E m → (f (word i)).side = true ∧
      ∀ zs j, m ≤ j → j < N →
        (bit ((f (word i)).out zs) j = true ↔ (ans i = true ↔ i ≤ j))) ∧
    (∀ i, i < E m → ans i ≠ true → ∃ l, l ≤ i ∧ ans l ≠ true ∧
      ∀ v, v < l → ans v = true))

def HasClock (L : Launch P A W) (bit : W → X → Bool) (E : X → X) (N : X) : Prop :=
  ∀ m, m < N → ∃ p, ∀ a, ClockRows bit E N m (L p a)

/-- All open host obligations name arithmetic or a single round of
internal play. No cut, infinite strategy, or truth predicate is input. -/
def InternalWin (L : Launch P A W) (bit : W → X → Bool) (E : X → X) (N K : X) : Prop :=
  ∃ (fuel : Fuel X) (win : Verdict X W),
    fuel.Large K ∧ StrictMono E ∧ HasClock L bit E N ∧
    Unfolds L bit N fuel win ∧ win K (start K)


/-- At the next boundary the actual first choice is visible either as
a new save or as a completed row. -/
theorem reveal [Nonempty W] {J : Job W} {C : Post W} {S : List (Job W)}
    (ht : Tail J.left J S C) :
    ∃ r S', C r S' ∧ (J ∈ S' ∨ (J.left = 0 ∧ J.row = r)) := by
  cases he : J.left with
  | zero =>
    rw [he,Tail] at ht
    exact ⟨_,_,ht,Or.inr ⟨rfl,rfl⟩⟩
  | succ l =>
    rw [he,Tail] at ht
    have h : ∃ z, Tail l (J.next z) (J :: S) C := by
      split at ht
      · exact ht
      · exact ⟨Classical.arbitrary _,ht _⟩
    obtain ⟨_,hz⟩ := h
    obtain ⟨_,_,hs,hc⟩ := hz.finish
    exact ⟨_,_,hc,Or.inl (hs List.mem_cons_self)⟩

theorem respond_to [Nonempty W] {J : Job W} (z : W)
    (ht : Tail J.left J [] (Continue bit N win k s f)) :
    ∃ t, win k t ∧ Advance bit s.showView t.showView ∧ Respond J z t.showView := by
  unfold Respond
  cases he : J.left with
  | zero =>
    rw [he,Tail] at ht
    obtain ⟨b,hb,hw⟩ := ht
    exact ⟨_,hw,hb.advance _ _ _,Or.inl rfl⟩
  | succ l =>
    rw [he,Tail] at ht
    have sub (w : W) (hw : Tail l (J.next w) [J] (Continue bit N win k s f)) :
        ∃ t, win k t ∧ Advance bit s.showView t.showView ∧ t.showView.front (J.next w) := by
      have eq : (J.next w).left = l := by simp [Job.next,he]
      rw [← eq] at hw
      obtain ⟨r,S,⟨b,hb,hk⟩,h⟩ := reveal hw
      refine ⟨_,hk,hb.advance _ _ _,?_⟩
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

variable [Nonempty W] [Nonempty P]

theorem Accepted.play (hp : Accepted bit N win k s f) (w : W) :
    ∃ zs S b, Inspect bit N s b ∧ win k (s.push f ⟨(f w).side,(f w).out zs⟩ S b) := by
  obtain ⟨zs,S,_,b,hb,hw⟩ := (hp.1 f (Or.inl rfl) w).finish
  exact ⟨zs,S,b,hb,hw⟩

theorem service (u : Unfolds L bit N fuel win) (hw : win (fuel.next k) s)
    (q : Request P A W) :
    ∃ t, win k t ∧ Advance bit s.showView t.showView ∧ Serve L s.showView q t.showView := by
  rcases q with p | ⟨a,z⟩
  · obtain ⟨v,hp⟩ := u _ _ hw p
    obtain ⟨_,_,_,hb,h⟩ := hp.play (Classical.arbitrary W)
    exact ⟨_,h,hb.advance _ _ _,v,fun w => Or.inr (.inl ⟨_,Or.inl rfl,w,rfl⟩)⟩
  · let p := Classical.arbitrary P
    obtain ⟨v,hp⟩ := u _ _ hw p
    let f := L p v
    let J := resume L a
    by_cases hj : Tail J.left J [] (Continue bit N win k s f)
    · obtain ⟨t,h,hb,hr⟩ := respond_to z hj
      exact ⟨t,h,hb,fun _ => hr⟩
    · obtain ⟨_,_,_,hb,h⟩ := hp.play (Classical.arbitrary W)
      refine ⟨_,h,hb.advance _ _ _,?_⟩
      intro hf
      change s.saved J ∨ (∃ g, s.book g ∧ ∃ w, g w = J) ∨ (J.left = 0 ∧ s.rows J.row) at hf
      rcases hf with hS|⟨g,hg,w,he⟩|⟨he,hr⟩
      · exact (hj (hp.2 J hS)).elim
      · apply False.elim
        apply hj
        rw [← he]
        exact hp.1 g (Or.inr hg) w
      · change Respond J z _
        rw [Respond,ite_eq_left he]
        exact Or.inr hr


/-- A viable ledger has an above-standard remaining budget. -/
def Alive (fuel : Fuel X) (win : Verdict X W) (s : Ledger X W) : Prop :=
  ∃ k, fuel.Large k ∧ win k s

theorem Alive.tick (u : Unfolds L bit N fuel win) (h : Alive fuel win s) :
    ∃ t, Inspect bit N s t.time ∧ Alive fuel win t ∧ Advance bit s.showView t.showView := by
  obtain ⟨_,hk,hw⟩ := h
  obtain ⟨k,rfl,hk₀⟩ := hk.spend
  obtain ⟨_,hp⟩ := u _ _ hw (Classical.arbitrary P)
  obtain ⟨_,_,_,hb,h⟩ := hp.play (Classical.arbitrary W)
  exact ⟨_,hb,⟨k,hk₀,h⟩,hb.advance _ _ _⟩

theorem Alive.inside (u : Unfolds L bit N fuel win) (h : Alive fuel win s) :
    s.time < N := by
  obtain ⟨_,hb,_⟩ := h.tick u
  exact lt_of_lt_of_le hb.1 hb.2.1

/-- Play one policy twice, then observe two common windows. -/
theorem paired (u : Unfolds L bit N fuel win) (hk : fuel.Large k)
    (hp : Accepted bit N win k s f) (w v : W) :
    ∃ (xs ys : List W) (a b c : X),
      s.time < a ∧ a < b ∧ b < c ∧ c ≤ N ∧
      (Flash bit ((f w).out xs) a b ↔ (f w).side = true) ∧
      (Flash bit ((f v).out ys) a b ↔ (f v).side = true) ∧
      (Flash bit ((f v).out ys) b c ↔ (f v).side = true) := by
  obtain ⟨l,rfl,hl⟩ := hk.spend
  obtain ⟨xs,S,t,h₁,hw⟩ := hp.play w
  obtain ⟨a,hp'⟩ := u _ _ hw (Classical.arbitrary P)
  obtain ⟨ys,_,_,_,h₂,hv⟩ := (hp'.1 f (Or.inr (Or.inl rfl)) v).finish
  obtain ⟨r,hb,hr,ha⟩ := Alive.tick u (s := _) ⟨l,hl,hv⟩
  obtain ⟨q,hc,_⟩ := hr.tick u
  exact ⟨xs,ys,_,r.time,q.time,lt_trans h₁.1 h₂.1,hb.1,hc.1,hc.2.1,
    hb.2.2 _ (Or.inr (Or.inl rfl)),hb.2.2 _ (Or.inl rfl),
    hc.2.2 _ (ha.rows _ (Or.inl rfl))⟩

/-- If there were a first wrong answer at l, force a hit for the
preceding address, followed by a hit for l. Adjacency of host times
forces the second hit at or above l. -/
theorem clock_reach (u : Unfolds L bit N fuel win) (hk : fuel.Large k)
    (hp : Accepted bit N win k s f) (rows : ClockRows bit E N s.time f)
    (i : X) (hi : i < E s.time) :
    ∃ t, Alive fuel win t ∧ Advance bit s.showView t.showView ∧ i ≤ t.time := by
  rcases rows with ⟨v,w,hv,hw,hn⟩|⟨word,ans,hout,hmin⟩
  · obtain ⟨xs,ys,a,b,c,ha,hb,hc,hd,hx,hy,_⟩ := paired u hk hp v w
    rcases hn xs ys a ha.le (lt_of_lt_of_le (lt_trans hb hc) hd) with h|h
    · exact absurd (hx.mp ⟨a,le_rfl,hb,h⟩) (by simp [hv])
    · exact absurd (hy.mp ⟨a,le_rfl,hb,h⟩) (by simp [hw])
  have yes : ans i = true := by
    by_contra hn
    obtain ⟨l,hle,hno,hgood⟩ := hmin i hi hn
    have hl := lt_of_le_of_lt hle hi
    by_cases h₀ : l = fuel.base
    · obtain ⟨xs,_,_,_,_,ha,_,hc,hd,hx,_⟩ := paired u hk hp (word l) (word l)
      obtain ⟨j,hj,hb,h⟩ := hx.mpr (hout l hl).1
      apply hno
      exact ((hout l hl).2 xs j (le_trans ha.le hj)
        (lt_of_lt_of_le (lt_trans hb hc) hd) |>.mp h).mpr (h₀ ▸ fuel.least j)
    obtain ⟨v,hv⟩ := fuel.prev l (lt_of_le_of_ne (fuel.least l) (Ne.symm h₀))
    have hv' := (fuel.step _ _).mp hv.le
    have hvE := lt_trans hv' hl
    obtain ⟨xs,ys,a,b,c,ha,hb,hc,hd,hx,_,hy⟩ := paired u hk hp (word v) (word l)
    obtain ⟨j,hj,hjb,hf⟩ := hx.mpr (hout v hvE).1
    obtain ⟨z,hz,hzc,hg⟩ := hy.mpr (hout l hl).1
    have hvj := ((hout v hvE).2 xs j (le_trans ha.le hj)
      (lt_of_lt_of_le (lt_trans hjb hc) hd) |>.mp hf).mp (hgood _ hv')
    have hvz := lt_of_le_of_lt hvj (lt_of_lt_of_le hjb hz)
    apply hno
    apply ((hout l hl).2 ys z (le_trans (lt_trans ha hb).le hz)
      (lt_of_lt_of_le hzc hd) |>.mp hg).mpr
    exact hv ▸ (fuel.step v z).mpr hvz
  obtain ⟨xs,S,b,hb,h⟩ := hp.play (word i)
  obtain ⟨t,ht,hk',ha⟩ := Alive.tick u (s := _) ⟨k,hk,h⟩
  obtain ⟨j,hj,hjt,hb'⟩ := (ht.2.2 _ (Or.inl rfl)).mpr (hout i hi).1
  have hij := ((hout i hi).2 xs j (le_trans hb.1.le hj)
    (lt_of_lt_of_le hjt ht.2.1) |>.mp hb').mp yes
  exact ⟨t,hk',(hb.advance _ _ _).trans ha,le_trans hij hjt.le⟩


def Continuing (fuel : Fuel X) (win : Verdict X W) (v : View X W) :=
  ∃ s, s.showView = v ∧ Alive fuel win s

/-- First handle the request, then register a clock at the new time.
The old exponential lies strictly below the new address limit. -/
theorem extendible (u : Unfolds L bit N fuel win) (hc : HasClock L bit E N)
    (he : StrictMono E) :
    Extendible L bit E (Continuing fuel win) := by
  rintro _ ⟨s,rfl,k,hk,hw⟩ q
  obtain ⟨l,rfl,hl⟩ := hk.spend
  obtain ⟨t,ht,ha,hq⟩ := service u hw q
  have inside := Alive.inside u (s := t) ⟨l,hl,ht⟩
  obtain ⟨p,hp⟩ := hc t.time inside
  obtain ⟨j,rfl,hj⟩ := hl.spend
  obtain ⟨a,hh⟩ := u _ _ ht p
  obtain ⟨v,hv,hb,hg⟩ := clock_reach u hj hh (hp a) _ (he ha.lt)
  exact ⟨v.showView,⟨v,rfl,hv⟩,ha.trans hb,hg,hq.later hb⟩

theorem InternalWin.common_cut [Countable P] [Countable A] [Countable W]
    (hw : InternalWin L bit E N K) (mono : Monotone E) :
    ∃ I : X → Prop, I K ∧ (∀ x, I x → x < N) ∧
      (∀ x y, I x → y ≤ x → I y) ∧ (∀ x, I x → ∃ y, I y ∧ x < y) ∧
      (∀ x, I x → I (E x)) ∧ DeterminedOn L bit I := by
  obtain ⟨fuel,win,hK,he,hc,u,h⟩ := hw
  refine Lower.common_cut (extendible u hc he)
    (show Continuing fuel win (start K).showView from ⟨_,rfl,K,hK,h⟩) mono N ?_
  rintro _ ⟨s,rfl,hs⟩
  exact (hs.inside u).le

end Replay.Host
