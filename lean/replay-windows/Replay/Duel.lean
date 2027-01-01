module
public import Replay.StrategyCode

@[expose] public section

/-! Two opposite policies have a joint play in the cut. Existence comes
from a finite iteration in each factor. Uniqueness uses the least difference
of represented words and applies to arbitrary causal response maps. -/
set_option autoImplicit false
open Filter
namespace Replay.Product.Family
open Lower Upper
noncomputable section

variable {d n : ℕ} {G : Family d} {I : G.Tick → Prop}

/-- Each step settles one more A bit, since B can use the current A bit
but A can use only earlier B bits. -/
def duelRound (p q : Policy n) : ℕ → Word n
  | 0 => zero n
  | k+1 => p.reply (q.reply (duelRound p q k))

def duelWord (p q : Policy n) : Word n := duelRound p q n

structure DuelClosed (G : Family d) : Prop extends BinaryClosed G where
  duel : ∀ a b i, G.word (.app 19 [a,b]) i = duelWord (G.pol a i) (G.pol b i)

def unpackTape (c : Word n) : Policy n :=
  ⟨readBit c 0,fun _ x => readBit c (prefixKey x)⟩

structure TapeClosed (G : Family d) : Prop extends DuelClosed G where
  unpack : ∀ w i, G.pol (.app 25 [w]) i = unpackTape (G.word w i)

theorem agree_reply (p : Policy n) (x y : Word n) (j : Fin n)
    (e : ∀ i : Fin n, i.val < obs p.side j.val → x i = y i) :
    p.reply x j = p.reply y j := by
  apply congrArg (p.act j)
  funext i
  exact e ⟨i.val,lt_of_lt_of_le i.isLt (obs_le p.side j)⟩ i.isLt

theorem duel_fixed (p q : Policy n) (hp : p.side = true) (hq : q.side = false) :
    duelWord p q = p.reply (q.reply (duelWord p q)) := by
  have h (k : ℕ) : ∀ j : Fin n, j.val < k →
      duelRound p q k j = p.reply (q.reply (duelRound p q k)) j := by
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      rw [duelRound]
      apply agree_reply
      intro i hi
      simp [obs,hp] at hi
      apply agree_reply
      intro l hl
      simp [obs,hq] at hl
      exact ih l (by omega)
  exact funext fun j => h n j j.isLt

theorem duel_exists (h : DuelClosed G) (hc : G.Cut I) {a b : Name}
    (ha : G.side a = true) (hb : G.side b = false) :
    ∃ x y : Domain I, x = respond a y ∧ y = respond b x := by
  let x : Name := .app 19 [a,b]
  let y := answer b x
  refine ⟨embed I x,embed I y,?_,(actual_reply h.toClosed hc b x).symm⟩
  rw [actual_reply h.toClosed hc]
  apply Subtype.ext
  funext j
  have hs : ∀ᶠ i in U, (G.pol a i).side = G.side a := agrees _
  have ht : ∀ᶠ i in U, (G.pol b i).side = G.side b := agrees _
  obtain ⟨i,hp,hq,hx,hy⟩ := (hs.and (ht.and
    ((G.digit_eq x j.val).and (G.digit_eq (answer a y) j.val)))).exists
  apply hx.symm.trans
  apply Eq.trans _ hy
  unfold y x
  rw [h.reply,h.reply,h.duel]
  exact congrArg (fun w => readBit w (coord j.val i))
    (duel_fixed _ _ (hp.trans ha) (hq.trans hb))

theorem least_disagreement (h : G.Closed) (hc : G.Cut I) {x y : Domain I} (ne : x ≠ y) :
    ∃ j : Subtype I, x.val j ≠ y.val j ∧ ∀ t, t < j → x.val t = y.val t := by
  obtain ⟨u,rfl⟩ := embed_onto I x
  obtain ⟨v,rfl⟩ := embed_onto I y
  obtain ⟨t,ht⟩ : ∃ t : Subtype I, G.digit u t.val ≠ G.digit v t.val := by
    by_contra e
    apply ne
    apply Subtype.ext
    funext t
    exact Classical.byContradiction fun h => e ⟨t,h⟩
  let j := stamp G.num (.app 9 [u,v])
  have hj : ∀ᶠ i in U, coord j i = firstDiff (G.word u i) (G.word v i) :=
    (coord_stamp G.num _).mono fun _ e => e.trans (h.diff _ _ _)
  have minimal (t : Subtype I) (ht : G.digit u t.val ≠ G.digit v t.val) :
      j ≤ t.val ∧ G.digit u j ≠ G.digit v j := by
    have hh : ∀ᶠ i in U, coord j i ≤ coord t.val i ∧ G.digit u j ≠ G.digit v j := by
      apply (hj.and ((G.digit_eq u t.val).and ((G.digit_eq v t.val).and
        ((G.digit_eq u j).and (G.digit_eq v j))))).mono
      rintro i ⟨he,hu,hv,huj,hvj⟩
      have hn : readBit (G.word u i) (coord t.val i) ≠ readBit (G.word v i) (coord t.val i) := by
        rw [hu,hv]
        exact ht
      have hf := firstDiff_spec hn
      rw [← he,huj,hvj] at hf
      exact hf
    obtain ⟨_,_,hne⟩ := hh.exists
    exact ⟨loc_le.mpr (hh.mono fun _ e => e.1),hne⟩
  obtain ⟨hjle,hne⟩ := minimal t ht
  refine ⟨⟨j,hc.2.2.1 _ _ t.property hjle⟩,hne,fun z hz => ?_⟩
  by_contra hbad
  exact not_le_of_gt hz (minimal z hbad).1

theorem duel_unique (h : G.Closed) (hc : G.Cut I) {f g : Domain I → Domain I}
    (hf : Causal true f) (hg : Causal false g) {x y u v : Domain I}
    (hx : x = f y) (hy : y = g x) (hu : u = f v) (hv : v = g u) :
    x = u ∧ y = v := by
  have e : x = u := by
    by_contra hn
    obtain ⟨j,hj,he⟩ := least_disagreement h hc hn
    apply hj
    rw [hx,hu]
    apply hf
    intro t ht
    have hlt : t < j := by simpa [visible] using ht
    rw [hy,hv]
    apply hg
    intro r hr
    exact he r (lt_of_le_of_lt (hr.elim (fun e => e.le) And.right) hlt)
  exact ⟨e,by rw [hy,hv,e]⟩

theorem respond_causal (h : G.Closed) (hc : G.Cut I) (a : Name) :
    Causal (I := I) (G.side a) (respond a) := by
  intro x y j he
  apply causal_reply h hc
  intro t ht
  exact (congrFun (congrArg Subtype.val (embed_choose x)) t).trans
    ((he t ht).trans (congrFun (congrArg Subtype.val (embed_choose y)) t).symm)

/-- Two winning response maps realized by internal policies must be on
the same side, for any choice of payoff relation on the cut. -/
theorem same_payoff_side (h : DuelClosed G) (hc : G.Cut I) (D : Domain I → Domain I → Prop)
    {a b : Name}
    (ha : ∀ w, (if G.side a then D (respond a w) w else D w (respond a w)) ↔ G.side a = true)
    (hb : ∀ w, (if G.side b then D (respond b w) w else D w (respond b w)) ↔ G.side b = true) :
    G.side a = G.side b := by
  have no {p q : Name}
      (hp : ∀ w, (if G.side p then D (respond p w) w else D w (respond p w)) ↔ G.side p = true)
      (hq : ∀ w, (if G.side q then D (respond q w) w else D w (respond q w)) ↔ G.side q = true)
      (hs : G.side p = true) (ht : G.side q = false) : False := by
    obtain ⟨x,y,hx,hy⟩ := duel_exists h hc hs ht
    have h1 := hp y
    have h2 := hq x
    simp [hs,← hx] at h1
    simp [ht,← hy] at h2
    exact h2 h1
  cases hs : G.side a <;> cases ht : G.side b
  · rfl
  · exact (no hb ha ht hs).elim
  · exact (no ha hb hs ht).elim
  · rfl

theorem same_winning_side (h : DuelClosed G) (hc : G.Cut I) {p a b : Name}
    (ha : Won (I := I) p (G.side a) (respond a))
    (hb : Won (I := I) p (G.side b) (respond b)) : G.side a = G.side b :=
  same_payoff_side h hc (Game p) ha.2 hb.2

/-- Reading a represented set as an arbitrary policy table is total.
At the finite horizon, out-of-range reads default to false. -/
theorem tape_strategy (h : TapeClosed G) (hc : G.Cut I) (c : Domain I) :
    ∃ a, c.val (beginning hc) = G.side a ∧
      ∀ b x y, Reads hc c b x y ↔ b = G.side a ∧ y = respond a x := by
  obtain ⟨v,rfl⟩ := embed_onto I c
  let a : Name := .app 25 [v]
  have head : (embed I v).val (beginning hc) = G.side a := by
    have ha : ∀ᶠ i in U, (G.pol a i).side = G.side a := agrees _
    obtain ⟨i,hx,hy,hs⟩ := ((G.digit_eq v G.origin).and (G.origin_eq.and ha)).exists
    apply hx.symm.trans
    apply Eq.trans _ hs
    unfold a
    rw [hy,h.unpack]
    rfl
  have bits (w : Domain I) (j : Subtype I) :
      (embed I v).val (policyIndex h.toPolicyClosed hc a w j) = (respond a w).val j := by
    let k := policyIndex h.toPolicyClosed hc a w j
    obtain ⟨i,hx,hy,hj,he⟩ := ((G.digit_eq v k.val).and
      ((G.digit_eq (answer a (choose w)) j.val).and ((inside hc j).and
      (policyTick_eq h.toPolicyClosed a (choose w) j.val)))).exists
    change coord k.val i = _ at he
    apply hx.symm.trans
    apply Eq.trans _ hy
    rw [he,h.reply,policyAddr,dite_eq_left hj]
    conv => rhs; rw [readBit,dite_eq_left hj]
    unfold a
    rw [h.unpack]
    rfl
  refine ⟨a,head,fun b x y => ⟨?_,?_⟩⟩
  · rintro ⟨hb,hy⟩
    have he := hb.symm.trans head
    refine ⟨he,Subtype.ext (funext fun j => ?_)⟩
    obtain ⟨r,hr,hj⟩ := hy j
    rw [he] at hr
    have eq := hr.unique h.toBinaryClosed hc (policyIndex_spec h.toPolicyClosed hc a x j)
    exact hj.symm.trans ((congrArg (embed I v).val eq).trans (bits x j))
  · rintro ⟨rfl,rfl⟩
    exact ⟨head,fun j => ⟨_,policyIndex_spec h.toPolicyClosed hc a x j,bits x j⟩⟩

theorem tape_total (h : TapeClosed G) (hc : G.Cut I) (c x : Domain I) :
    ∃! y, Reads hc c (c.val (beginning hc)) x y := by
  obtain ⟨a,ha,he⟩ := tape_strategy h hc c
  exact ⟨respond a x,(he _ _ _).mpr ⟨ha,rfl⟩,fun y hy => ((he _ _ _).mp hy).2⟩

theorem tape_causal (h : TapeClosed G) (hc : G.Cut I) {c x y x' y' : Domain I} {b : Bool}
    (hx : Reads hc c b x y) (hx' : Reads hc c b x' y') (j : Subtype I)
    (he : ∀ t, visible b t j → x.val t = x'.val t) : y.val j = y'.val j := by
  obtain ⟨a,_,eq⟩ := tape_strategy h hc c
  obtain ⟨rfl,rfl⟩ := (eq _ _ _).mp hx
  rw [((eq _ _ _).mp hx').2]
  exact respond_causal h.toClosed hc a x x' j he

theorem tape_duel (h : TapeClosed G) (hc : G.Cut I) {c e : Domain I}
    (ha : c.val (beginning hc) = true) (hb : e.val (beginning hc) = false) :
    ∃! z : Domain I × Domain I, Reads hc c true z.2 z.1 ∧ Reads hc e false z.1 z.2 := by
  obtain ⟨a,hs,ea⟩ := tape_strategy h hc c
  obtain ⟨b,ht,eb⟩ := tape_strategy h hc e
  have hp := hs.symm.trans ha
  have hq := ht.symm.trans hb
  obtain ⟨x,y,hx,hy⟩ := duel_exists h.toDuelClosed hc hp hq
  refine ⟨(x,y),⟨(ea _ _ _).mpr ⟨hp.symm,hx⟩,(eb _ _ _).mpr ⟨hq.symm,hy⟩⟩,?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  have hf := respond_causal h.toClosed hc a
  have hg := respond_causal h.toClosed hc b
  rw [hp] at hf
  rw [hq] at hg
  obtain ⟨hu',hv'⟩ := duel_unique h.toClosed hc hf hg
    ((ea _ _ _).mp hu).2 ((eb _ _ _).mp hv).2 hx hy
  exact Prod.ext hu' hv'

def TapeWins (hc : G.Cut I) (D : Domain I → Domain I → Prop) (b : Bool) (c : Domain I) : Prop :=
  c.val (beginning hc) = b ∧ ∀ x y, Reads hc c b x y →
    ((if b then D y x else D x y) ↔ b = true)

theorem same_tape_winning_side (h : TapeClosed G) (hc : G.Cut I)
    {D : Domain I → Domain I → Prop} {b b' : Bool} {c c' : Domain I}
    (ha : TapeWins hc D b c) (hb : TapeWins hc D b' c') : b = b' := by
  obtain ⟨p,hs,ep⟩ := tape_strategy h hc c
  obtain ⟨q,ht,eq⟩ := tape_strategy h hc c'
  have hp := ha.1.symm.trans hs
  have hq := hb.1.symm.trans ht
  subst b b'
  exact same_payoff_side h.toDuelClosed hc D
    (fun w => ha.2 _ _ ((ep _ w _).mpr ⟨rfl,rfl⟩))
    (fun w => hb.2 _ _ ((eq _ w _).mpr ⟨rfl,rfl⟩))

theorem tape_won_iff (h : TapeClosed G) (hc : G.Cut I) (p : Name) (b : Bool) :
    (∃ c, TapeWins hc (Game p) b c) ↔ ∃ a, G.side a = b ∧ Won (I := I) p b (respond a) := by
  constructor
  · rintro ⟨c,hc'⟩
    obtain ⟨a,ha,he⟩ := tape_strategy h hc c
    have hb := hc'.1.symm.trans ha
    subst b
    exact ⟨a,rfl,respond_causal h.toClosed hc a,
      fun w => hc'.2 _ _ ((he _ w _).mpr ⟨rfl,rfl⟩)⟩
  · rintro ⟨a,rfl,_,hw⟩
    obtain ⟨c,he⟩ := represented_strategy h.toBinaryClosed hc a
    let x := embed I root
    refine ⟨c,((he _ x _).mpr ⟨rfl,rfl⟩).1,?_⟩
    intro w y hy
    rw [((he _ _ _).mp hy).2]
    exact hw w

end
end Replay.Product.Family
