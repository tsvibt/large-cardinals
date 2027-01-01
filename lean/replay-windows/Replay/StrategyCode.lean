module
public import Replay.Induction
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! One represented set codes a public bit strategy on the cut.
Address zero stores the side. An observed word of length l is indexed
by its little-endian value plus 2^l, including all leading zeros. -/
set_option autoImplicit false
open Filter
namespace Replay.Product.Family
open Lower Upper
noncomputable section

variable {d n m : ℕ} {G : Family d} {I : G.Tick → Prop}

def prefixKey (w : Word n) : ℕ := 2^n + Clock.value w

theorem word_binary (w : Word n) : ∃ i, i < 2^n ∧ Clock.digits n i = w := by
  have bij : Function.Bijective (fun i : Fin (2^n) => Clock.digits n i.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨Clock.digits_inj n,by simp [Word]⟩
  obtain ⟨i,he⟩ := bij.2 w
  exact ⟨i.val,i.isLt,he⟩

theorem prefix_bounds (w : Word n) :
    2^n ≤ prefixKey w ∧ prefixKey w < 2^(n+1) := by
  obtain ⟨i,hi,rfl⟩ := word_binary w
  rw [prefixKey,Clock.decode hi,Nat.pow_succ]
  omega

theorem prefix_length {x : Word n} {y : Word m} (he : prefixKey x = prefixKey y) : n = m := by
  obtain ⟨hx,hx'⟩ := prefix_bounds x
  obtain ⟨hy,hy'⟩ := prefix_bounds y
  rcases lt_trichotomy n m with h|h|h
  · have h' : 2^(n+1) ≤ 2^m := Nat.pow_le_pow_right (by decide) h
    omega
  · exact h
  · have h' : 2^(m+1) ≤ 2^n := Nat.pow_le_pow_right (by decide) h
    omega

theorem prefix_injective : Function.Injective (prefixKey (n := n)) := by
  intro x y he
  obtain ⟨i,hi,rfl⟩ := word_binary x
  obtain ⟨j,hj,rfl⟩ := word_binary y
  rw [prefixKey,prefixKey,Clock.decode hi,Clock.decode hj] at he
  exact congrArg (Clock.digits n) (Nat.add_left_cancel he)

def policyAddr (p : Policy n) (w : Word n) (j : ℕ) : ℕ :=
  if hj : j < n then prefixKey (trunc w _ (obs_le p.side ⟨j,hj⟩)) else 0

def policyTape (p : Policy n) : Word n := by
  classical
  exact fun i => if i.val = 0 then p.side
    else decide (∃ j : Fin n, ∃ x : Word (obs p.side j.val), prefixKey x = i.val ∧ p.act j x = true)

structure PolicyClosed (G : Family d) : Prop extends Rich G where
  addr : ∀ a w t i, G.num (.app 22 [a,w,t]) i = policyAddr (G.pol a i) (G.word w i) (G.num t i)
  tape : ∀ a i, G.word (.app 23 [a]) i = policyTape (G.pol a i)

theorem policyAddr_lt (p : Policy n) (w : Word n) (j : ℕ) : policyAddr p w j < 2^(j+2) := by
  rw [policyAddr]
  split
  · apply lt_of_lt_of_le (prefix_bounds _).2
    apply Nat.pow_le_pow_right (by decide)
    unfold obs
    dsimp only
    split <;> omega
  · exact Nat.pow_pos (by decide)

theorem tape_at (p : Policy n) (w : Word n) (j : Fin n)
    (hi : policyAddr p w j.val < n) :
    readBit (policyTape p) (policyAddr p w j.val) = p.reply w j := by
  classical
  rw [readBit,dite_eq_left hi]
  let x := trunc w _ (obs_le p.side j)
  have hx : policyAddr p w j.val = prefixKey x := by
    rw [policyAddr,dite_eq_left j.isLt]
  have hpos := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) (prefix_bounds x).1
  rw [policyTape,ite_eq_right (show ¬policyAddr p w j.val = 0 by omega)]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨k,u,hkey,hbit⟩
    have he : prefixKey u = prefixKey x := hkey.trans hx
    have hk : k = j := by
      have e := prefix_length he
      apply Fin.ext
      unfold obs at e
      split at e <;> omega
    subst k
    rw [prefix_injective he] at hbit
    exact hbit
  · intro hbit
    exact ⟨j,x,hx.symm,hbit⟩

def policyTick (G : Family d) (a w : Name) (j : G.Tick) : G.Tick :=
  stamp G.num (.app 22 [a,w,rep j])

theorem policyTick_eq (h : PolicyClosed G) (a w : Name) (j : G.Tick) :
    ∀ᶠ i in U, coord (G.policyTick a w j) i =
      policyAddr (G.pol a i) (G.word w i) (coord j i) :=
  (coord_stamp G.num _).mono fun _ e => e.trans (h.addr _ _ _ _)

theorem policyTick_bound (h : PolicyClosed G) (a w : Name) (j : G.Tick) :
    G.policyTick a w j < G.exp (successor (successor j)) := by
  apply loc_lt.mpr
  apply ((policyTick_eq h a w j).and ((G.exp_eq (successor (successor j))).and
    ((successor_eq h.toRich (successor j)).and (successor_eq h.toRich j)))).mono
  rintro i ⟨he,hu,h2,h1⟩
  rw [he,hu,h2,h1]
  exact policyAddr_lt _ _ _

def policyIndex (h : PolicyClosed G) (hc : G.Cut I) (a : Name) (w : Domain I)
    (j : Subtype I) : Subtype I :=
  ⟨G.policyTick a (choose w) j.val,
    hc.2.2.1 _ _ (hc.2.2.2.2 _ (nextTime h.toRich hc (nextTime h.toRich hc j)).property)
      (policyTick_bound h _ _ _).le⟩

theorem finite_addr_iff {p q : Policy n} (h : p.side = q.side) {x y : Word n}
    {j k : ℕ} (hj : j < n) (hk : k < n) :
    policyAddr p x j = policyAddr q y k ↔
      j = k ∧ ∀ l, l < obs p.side j → readBit x l = readBit y l := by
  rw [policyAddr,policyAddr,dite_eq_left hj,dite_eq_left hk]
  constructor
  · intro he
    have he' := prefix_length he
    rw [← h] at he'
    have hc : j = k := by
      dsimp only [obs] at he'
      split at he' <;> omega
    subst k
    refine ⟨rfl,?_⟩
    have eq : trunc x _ (obs_le p.side ⟨j,hj⟩) =
        trunc y _ (obs_le p.side ⟨j,hj⟩) := by
      apply prefix_injective
      exact he.trans (by rw [h])
    intro l hl
    have hi : l < n := lt_of_lt_of_le hl (obs_le p.side ⟨j,hj⟩)
    rw [readBit,readBit,dite_eq_left hi,dite_eq_left hi]
    exact congrFun eq ⟨l,hl⟩
  · rintro ⟨rfl,he⟩
    exact (congrArg prefixKey (trunc_eq (obs_le p.side ⟨j,hj⟩) he)).trans (by rw [h])

/-- Address equality is exactly agreement on all visible bits, with
no dependence on the particular policy or choice of representatives. -/
theorem policyIndex_eq_iff (h : PolicyClosed G) (hc : G.Cut I)
    {a b : Name} (hab : G.side a = G.side b) (x y : Domain I) (j k : Subtype I) :
    policyIndex h hc a x j = policyIndex h hc b y k ↔
      j = k ∧ ∀ l, visible (G.side a) l j → x.val l = y.val l := by
  have ha : ∀ᶠ i in U, (G.pol a i).side = G.side a := agrees _
  have hb : ∀ᶠ i in U, (G.pol b i).side = G.side b := agrees _
  have eq : ∀ᶠ i in U, coord (policyIndex h hc a x j).val i =
      coord (policyIndex h hc b y k).val i ↔
      coord j.val i = coord k.val i ∧ ∀ t, t < obs (G.side a) (coord j.val i) →
        readBit (G.word (choose x) i) t = readBit (G.word (choose y) i) t := by
    apply ((policyTick_eq h a (choose x) j.val).and ((policyTick_eq h b (choose y) k.val).and
      ((inside hc j).and ((inside hc k).and (ha.and hb))))).mono
    rintro i ⟨hx,hy,hj,hk,h1,h2⟩
    dsimp only [policyIndex]
    rw [hx,hy,finite_addr_iff (h1.trans (hab.trans h2.symm)) hj hk,h1]
  have xeq (l : Subtype I) : G.digit (choose x) l.val = x.val l :=
    congrFun (congrArg Subtype.val (embed_choose x)) l
  have yeq (l : Subtype I) : G.digit (choose y) l.val = y.val l :=
    congrFun (congrArg Subtype.val (embed_choose y)) l
  constructor
  · intro e
    rw [e] at eq
    have ht := eq.mono fun _ hi => hi.mp rfl
    refine ⟨Subtype.ext (le_antisymm (loc_le.mpr (ht.mono fun _ hi => hi.1.le))
      (loc_le.mpr (ht.mono fun _ hi => hi.1.ge))),?_⟩
    intro l hl
    have hv : ∀ᶠ i in U, coord l.val i < obs (G.side a) (coord j.val i) := by
      rcases hl with hl|⟨hf,hl⟩
      · have lt : l.val < j.val := hl
        exact (loc_lt.mp lt).mono fun _ hh => by unfold obs; split <;> omega
      · have le : l.val ≤ j.val := hl
        exact (loc_le.mp le).mono fun _ hh => by simpa [obs,hf] using Nat.lt_succ_of_le hh
    obtain ⟨i,⟨_,he⟩,hi,hx,hy⟩ := (ht.and (hv.and
      ((G.digit_eq (choose x) l.val).and (G.digit_eq (choose y) l.val)))).exists
    exact (hx.trans (xeq l)).symm.trans ((he _ hi).trans (hy.trans (yeq l)))
  · rintro ⟨rfl,he⟩
    have hv := agree_prefix h.toClosed hc (choose x) (choose y) (G.side a) j
      (fun t ht => (xeq t).trans ((he t ht).trans (yeq t).symm))
    have ht := (eq.and hv).mono fun _ ⟨hi,hv⟩ => hi.mpr ⟨rfl,hv⟩
    exact Subtype.ext (le_antisymm (loc_le.mpr (ht.mono fun _ hi => hi.le))
      (loc_le.mpr (ht.mono fun _ hi => hi.ge)))

/-- One set codes both the side and all replies. The side bit at address
zero is distinct from every observation code. -/
theorem cut_policy_code (h : PolicyClosed G) (hc : G.Cut I) (a : Name) :
    ∃ c : Domain I, c.val (beginning hc) = G.side a ∧
      ∀ w j, c.val (policyIndex h hc a w j) = (respond a w).val j := by
  let v : Name := .app 23 [a]
  refine ⟨embed I v,?_,?_⟩
  · have ha : ∀ᶠ i in U, (G.pol a i).side = G.side a := agrees _
    obtain ⟨i,hx,hy,hi,hs⟩ := ((G.digit_eq v G.origin).and
      (G.origin_eq.and ((inside hc (beginning hc)).and ha))).exists
    change coord G.origin i < G.size i at hi
    apply hx.symm.trans
    apply Eq.trans _ hs
    rw [readBit,dite_eq_left hi]
    unfold v
    rw [h.tape,policyTape,ite_eq_left hy]
  · intro w j
    let k := policyIndex h hc a w j
    obtain ⟨i,hx,hy,hj,hk,he⟩ := ((G.digit_eq v k.val).and
      ((G.digit_eq (answer a (choose w)) j.val).and ((inside hc j).and
      ((inside hc k).and (policyTick_eq h a (choose w) j.val))))).exists
    change coord k.val i = _ at he
    apply hx.symm.trans
    apply Eq.trans _ hy
    rw [he] at hk ⊢
    unfold v
    rw [h.tape,h.reply]
    conv => rhs; rw [readBit,dite_eq_left hj]
    exact tape_at _ _ ⟨_,hj⟩ hk

/-- Numeric digit traces allow comparison with every visible bit of a
proposed address, including nonstandard bits below a given bound. -/
structure BinaryClosed (G : Family d) : Prop extends PolicyClosed G where
  bits : ∀ x i, G.word (.app 24 [x]) i = Clock.digits (G.size i) (G.num x i)

theorem prefix_bit (w : Word n) (l : Fin n) :
    (prefixKey w).testBit l.val = w l := by
  obtain ⟨z,hz,rfl⟩ := word_binary w
  rw [prefixKey,Clock.decode hz]
  have he := Nat.testBit_mod_two_pow (2^n+z) n l.val
  rw [Nat.add_mod_left,Nat.mod_eq_of_lt hz] at he
  simpa [Clock.digits,l.isLt] using he.symm

theorem addr_facts (p : Policy n) (w : Word n) {j : ℕ} (hj : j < n) :
    2^obs p.side j ≤ policyAddr p w j ∧ policyAddr p w j < 2^(obs p.side j+1) ∧
    ∀ l, l < obs p.side j → (policyAddr p w j).testBit l = readBit w l := by
  rw [policyAddr,dite_eq_left hj]
  let v := trunc w _ (obs_le p.side ⟨j,hj⟩)
  refine ⟨(prefix_bounds v).1,(prefix_bounds v).2,fun l hl => ?_⟩
  rw [readBit,dite_eq_left (lt_of_lt_of_le hl (obs_le p.side ⟨j,hj⟩))]
  exact prefix_bit v ⟨l,hl⟩

theorem same_binary {x y : ℕ} (hx : 2^n ≤ x ∧ x < 2^(n+1))
    (hy : 2^n ≤ y ∧ y < 2^(n+1))
    (he : ∀ l, l < n → x.testBit l = y.testBit l) : x = y := by
  have hm : x % (2^n) = y % (2^n) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases hi : i < n
    · rw [he i hi]
    · simp [hi]
  rw [Nat.pow_succ] at hx hy
  rw [Nat.mod_eq_sub_mod hx.1,Nat.mod_eq_sub_mod hy.1,
    Nat.mod_eq_of_lt (show x-2^n < 2^n by omega),
    Nat.mod_eq_of_lt (show y-2^n < 2^n by omega)] at hm
  omega

def numBit (r l : G.Tick) : Bool := bitLim fun i => (coord r i).testBit (coord l i)

theorem numBit_eq (h : BinaryClosed G) (hc : G.Cut I) (r : G.Tick) (l : Subtype I) :
    trace I (.app 24 [rep r]) l = numBit r l.val := by
  have he : ∀ᶠ i in U, (coord r i).testBit (coord l.val i) = numBit r l.val := agrees _
  obtain ⟨i,hi,h1,h2⟩ := ((inside hc l).and ((G.digit_eq (.app 24 [rep r]) l.val).and he)).exists
  apply h1.symm.trans
  rw [readBit,dite_eq_left hi,h.bits]
  exact h2

def extent (b : Bool) (j : G.Tick) : G.Tick := if b then j else successor j

theorem extent_eq (h : Rich G) (b : Bool) (j : G.Tick) :
    ∀ᶠ i in U, coord (extent b j) i = obs b (coord j i) := by
  cases b
  · exact successor_eq h j
  · exact Eventually.of_forall fun _ => rfl

theorem visible_eq (b : Bool) {l j : Subtype I} (hv : visible b l j) :
    ∀ᶠ i in U, coord l.val i < obs b (coord j.val i) := by
  rcases hv with h|⟨e,h⟩
  · have lt : l.val < j.val := h
    apply (loc_lt.mp lt).mono
    intro i hi
    unfold obs
    split <;> omega
  · have le : l.val ≤ j.val := h
    exact (loc_le.mp le).mono fun _ hi => by simpa [obs,e] using Nat.lt_succ_of_le hi

/-- The address relation does not mention a policy. It asks for one
leading 1 and for the lower bits to reproduce the visible history. -/
def Addressed (b : Bool) (w : Domain I) (j r : Subtype I) : Prop :=
  G.exp (extent b j.val) ≤ r.val ∧ r.val < G.exp (successor (extent b j.val)) ∧
  ∀ l : Subtype I, visible b l j → numBit r.val l.val = w.val l

theorem coord_range (h : Rich G) (b : Bool) (j r : G.Tick) :
    (G.exp (extent b j) ≤ r ∧ r < G.exp (successor (extent b j))) ↔
    ∀ᶠ i in U, 2^obs b (coord j i) ≤ coord r i ∧ coord r i < 2^(obs b (coord j i)+1) := by
  have he := (G.exp_eq (extent b j)).and ((G.exp_eq (successor (extent b j))).and
    ((successor_eq h (extent b j)).and (extent_eq h b j)))
  rw [loc_le,loc_lt,← eventually_and]
  constructor
  · intro hr
    apply (hr.and he).mono
    rintro i ⟨hi,h1,h2,h3,h4⟩
    rwa [h1,h2,h3,h4] at hi
  · intro hr
    apply (hr.and he).mono
    rintro i ⟨hi,h1,h2,h3,h4⟩
    rwa [h1,h2,h3,h4]

theorem policyIndex_spec (h : PolicyClosed G) (hc : G.Cut I) (a : Name) (w : Domain I)
    (j : Subtype I) : Addressed (G.side a) w j (policyIndex h hc a w j) := by
  let r := policyIndex h hc a w j
  have hs : ∀ᶠ i in U, (G.pol a i).side = G.side a := agrees _
  have key : ∀ᶠ i in U, (2^obs (G.side a) (coord j.val i) ≤ coord r.val i ∧
      coord r.val i < 2^(obs (G.side a) (coord j.val i)+1)) ∧
      ∀ l, l < obs (G.side a) (coord j.val i) →
        (coord r.val i).testBit l = readBit (G.word (choose w) i) l := by
    apply (hs.and ((inside hc j).and (policyTick_eq h a (choose w) j.val))).mono
    rintro i ⟨hi,hj,hk⟩
    change coord r.val i = _ at hk
    rw [hk,← hi]
    obtain ⟨l,u,hb⟩ := addr_facts (G.pol a i) (G.word (choose w) i) hj
    exact ⟨⟨l,u⟩,hb⟩
  obtain ⟨hl,hu⟩ := (coord_range h.toRich (G.side a) j.val r.val).mpr
    (key.mono fun _ hi => hi.1)
  refine ⟨hl,hu,fun t ht => ?_⟩
  have he : ∀ᶠ i in U, (coord r.val i).testBit (coord t.val i) = numBit r.val t.val := agrees _
  obtain ⟨i,hx,hv,hb,hd⟩ := (key.and ((visible_eq _ ht).and
    (he.and (G.digit_eq (choose w) t.val)))).exists
  exact hb.symm.trans ((hx.2 _ hv).trans (hd.trans
    (congrFun (congrArg Subtype.val (embed_choose w)) t)))

theorem Addressed.unique (h : BinaryClosed G) (hc : G.Cut I)
    {b : Bool} {w : Domain I} {j r s : Subtype I}
    (hr : Addressed b w j r) (hs : Addressed b w j s) : r = s := by
  have eq := agree_prefix h.toClosed hc (.app 24 [rep r.val]) (.app 24 [rep s.val]) b j
    (fun t ht => ((numBit_eq h hc _ t).trans (hr.2.2 _ ht)).trans
      ((numBit_eq h hc _ t).trans (hs.2.2 _ ht)).symm)
  have br := (coord_range h.toRich b j.val r.val).mp ⟨hr.1,hr.2.1⟩
  have bs := (coord_range h.toRich b j.val s.val).mp ⟨hs.1,hs.2.1⟩
  have he : ∀ᶠ i in U, coord r.val i = coord s.val i := by
    apply (eq.and (br.and (bs.and (inside hc j)))).mono
    rintro i ⟨hi,h1,h2,hj⟩
    apply same_binary h1 h2
    intro l hl
    have hn : l < G.size i := lt_of_lt_of_le hl (obs_le b ⟨_,hj⟩)
    have hex := hi l hl
    rw [readBit,readBit,dite_eq_left hn,dite_eq_left hn,h.bits,h.bits] at hex
    exact hex
  exact Subtype.ext (le_antisymm (loc_le.mpr (he.mono fun _ e => e.le))
    (loc_le.mpr (he.mono fun _ e => e.ge)))

/-- The observable relation of a policy tape on the cut's word domain. -/
def Reads (hc : G.Cut I) (c : Domain I) (b : Bool) (x y : Domain I) : Prop :=
  c.val (beginning hc) = b ∧
  ∀ j : Subtype I, ∃ r, Addressed b x j r ∧ c.val r = y.val j

theorem represented_strategy (h : BinaryClosed G) (hc : G.Cut I) (a : Name) :
    ∃ c : Domain I, ∀ b x y, Reads hc c b x y ↔ b = G.side a ∧ y = respond a x := by
  obtain ⟨c,hc0,hc1⟩ := cut_policy_code h.toPolicyClosed hc a
  refine ⟨c,fun b x y => ⟨?_,?_⟩⟩
  · rintro ⟨hb,hy⟩
    have he := hb.symm.trans hc0
    refine ⟨he,Subtype.ext (funext fun j => ?_)⟩
    obtain ⟨r,hr,hj⟩ := hy j
    rw [he] at hr
    have eq := hr.unique h hc (policyIndex_spec h.toPolicyClosed hc a x j)
    exact hj.symm.trans ((congrArg c.val eq).trans (hc1 x j))
  · rintro ⟨rfl,rfl⟩
    exact ⟨hc0,fun j => ⟨_,policyIndex_spec h.toPolicyClosed hc a x j,hc1 x j⟩⟩

end
end Replay.Product.Family
