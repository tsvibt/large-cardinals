module
public import Replay.Transfer

@[expose] public section

/-! Descend to the actual restrictions of the words. Internal agreement
is needed at every index below an arbitrary cut element, not just at
standard numerals. The least disagreement is itself a named time. -/
set_option autoImplicit false
open Filter
namespace Replay.Product
open Upper Lower
noncomputable section

variable {d n : ℕ}

def firstDiff (u v : Word n) : ℕ := by
  classical
  exact if h : ∃ j : ℕ, readBit u j ≠ readBit v j then Nat.find h else n

theorem firstDiff_spec {u v : Word n} {j : ℕ} (h : readBit u j ≠ readBit v j) :
    firstDiff u v ≤ j ∧ readBit u (firstDiff u v) ≠ readBit v (firstDiff u v) := by
  classical
  have he : ∃ j : ℕ, readBit u j ≠ readBit v j := ⟨j,h⟩
  rw [firstDiff,dite_eq_left he]
  exact ⟨Nat.find_min' he h,Nat.find_spec he⟩

namespace Family
variable (G : Family d)

/-- Close under eight specific operations in addition to the caller's list. -/
def enrich : Family d where
  size := G.size
  extra k i xs := match k,xs with
    | 0,[x,y] => {num := firstDiff x.word y.word}
    | 1,[a,w] => {word := a.policy.reply w.word}
    | 2,p :: x :: y :: zs => {word := output p.table x.word y.word (zs.map Data.word)}
    | 3,[x] => {word := fun j => decide (j.val = x.num)}
    | 4,[x] => {num := x.num + 1}
    | 5,[a] => {word := fun j => readBit (a.policy.reply (fun i => decide (i.val = j.val))) (j.val+1)}
    | 6,[] => {word := fun _ => true}
    | 7,[x] => {num := x.num - 1}
    | k+8,_ => G.extra k i xs
    | _,_ => {}

def answer (a w : Name) : Name := .app 10 [a,w]
def result (p x y : Name) (zs : List Name) : Name := .app 11 (p :: x :: y :: zs)

structure Closed : Prop where
  diff : ∀ x y i, G.num (.app 9 [x,y]) i = firstDiff (G.word x i) (G.word y i)
  reply : ∀ a w i, G.word (answer a w) i = (G.pol a i).reply (G.word w i)
  out : ∀ p x y zs i, G.word (result p x y zs) i =
    output (G.tab p i) (G.word x i) (G.word y i) (zs.map fun z => G.word z i)
  single : ∀ x i, G.word (.app 12 [x]) i = fun j => decide (j.val = G.num x i)

theorem enriched : G.enrich.Closed := by
  constructor
  · intro x y i
    unfold num
    rw [extra_spec (k := 0)]
    rfl
  · intro a w i
    unfold word answer
    rw [extra_spec (k := 1)]
    rfl
  · intro p x y zs i
    unfold word result
    rw [extra_spec (k := 2)]
    simp only [enrich,List.map_cons,List.map_map,Function.comp_def,tab]
  · intro x i
    unfold word
    rw [extra_spec (k := 3)]
    rfl

theorem preserved (k i : ℕ) (xs : List Name) :
    G.enrich.eval i (.app ((k+8)+9) xs) = G.extra k i (xs.map (G.enrich.eval i)) := by
  rw [extra_spec]
  rfl

variable {G} {I : G.Tick → Prop}

def trace (I : G.Tick → Prop) (w : Name) (t : Subtype I) : Bool := G.digit w t.val
def visible (a : Bool) {T : Type} [LinearOrder T] (i j : T) :=
  i < j ∨ (a = false ∧ i ≤ j)

theorem inside (hc : G.Cut I) (j : Subtype I) :
    ∀ᶠ i in U, coord j.val i < G.size i := by
  apply ((loc_lt.mp (hc.2.1 _ j.property)).and G.horizon_eq).mono
  exact fun i ⟨hj,hn⟩ => hn ▸ hj

theorem singleton_spec (h : G.Closed) (hc : G.Cut I) (j : Subtype I) :
    ∀ t : Subtype I, trace I (.app 12 [rep j.val]) t = true ↔ t = j := by
  intro t
  have ht := (inside hc t).and (G.digit_eq (.app 12 [rep j.val]) t.val)
  constructor
  · intro hx
    have he : ∀ᶠ i in U, coord t.val i = coord j.val i := by
      apply ht.mono
      rintro i ⟨hi,he⟩
      have := he.trans hx
      unfold coord at hi
      simpa [readBit,hi,h.single,coord] using this
    exact Subtype.ext (le_antisymm (loc_le.mpr (he.mono fun _ e => e.le))
      (loc_le.mpr (he.mono fun _ e => e.ge)))
  · rintro rfl
    obtain ⟨i,hi,he⟩ := ht.exists
    apply he.symm.trans
    unfold coord at hi
    simp [readBit,hi,h.single,coord]

theorem agree_prefix (h : G.Closed) (hc : G.Cut I) (x y : Name) (a : Bool)
    (j : Subtype I) (hs : ∀ t : Subtype I, visible a t j → trace I x t = trace I y t) :
    ∀ᶠ i in U, ∀ k, k < obs a (coord j.val i) →
      readBit (G.word x i) k = readBit (G.word y i) k := by
  classical
  by_contra hf
  have bad := Ultrafilter.eventually_not.mpr hf
  let l := stamp G.num (.app 9 [x,y])
  have hd : ∀ᶠ i in U, coord l i < obs a (coord j.val i) ∧
      readBit (G.word x i) (coord l i) ≠ readBit (G.word y i) (coord l i) := by
    apply (bad.and (coord_stamp G.num (.app 9 [x,y]))).mono
    rintro i ⟨hb,he⟩
    obtain ⟨k,hk⟩ := not_forall.mp hb
    obtain ⟨hk,hn⟩ := not_imp.mp hk
    obtain ⟨hl,hh⟩ := firstDiff_spec hn
    change coord l i = _ at he
    rw [he,h.diff]
    exact ⟨lt_of_le_of_lt hl hk,hh⟩
  have hv : visible a l j.val := by
    cases a
    · exact Or.inr ⟨rfl,loc_le.mpr (hd.mono fun _ hh => Nat.le_of_lt_succ hh.1)⟩
    · exact Or.inl (loc_lt.mpr (hd.mono fun _ hh => hh.1))
  have hl : l ≤ j.val := hv.elim (fun e => e.le) And.right
  have hi := hc.2.2.1 _ _ j.property hl
  have he : G.digit x l = G.digit y l := hs ⟨l,hi⟩ hv
  obtain ⟨i,⟨_,hn⟩,hx,hy⟩ := (hd.and ((G.digit_eq x l).and (G.digit_eq y l))).exists
  exact hn (hx.trans (he.trans hy.symm))

def side (G : Family d) (a : Name) := bitLim fun i => (G.pol a i).side

theorem trunc_eq {u v : Word n} {k : ℕ} (hk : k ≤ n)
    (h : ∀ l, l < k → readBit u l = readBit v l) : trunc u k hk = trunc v k hk := by
  funext j
  simpa [readBit,lt_of_lt_of_le j.isLt hk,trunc] using h j.val j.isLt

theorem causal_reply (h : G.Closed) (hc : G.Cut I) (a x y : Name) (j : Subtype I)
    (hs : ∀ t, visible (G.side a) t j → trace I x t = trace I y t) :
    trace I (answer a x) j = trace I (answer a y) j := by
  have ha : ∀ᶠ i in U, (G.pol a i).side = G.side a := agrees _
  obtain ⟨i,hi,he,hp,hx,hy⟩ := ((inside hc j).and (ha.and
    ((agree_prefix h hc x y _ j hs).and ((G.digit_eq (answer a x) j.val).and
      (G.digit_eq (answer a y) j.val))))).exists
  rw [← he] at hp
  apply hx.symm.trans
  apply Eq.trans _ hy
  rw [h.reply,h.reply,readBit,readBit,dite_eq_left hi,dite_eq_left hi]
  exact congrArg ((G.pol a i).act ⟨_,hi⟩) (trunc_eq (obs_le _ ⟨_,hi⟩) hp)


/-- The word domain consists of functions on the cut, with actual function
equality. There can be several names for one such function. -/
abbrev Domain (I : G.Tick → Prop) := Set.range (trace I)
def embed (I : G.Tick → Prop) (w : Name) : Domain I := ⟨trace I w,w,rfl⟩

theorem embed_onto (I : G.Tick → Prop) : Function.Surjective (embed I) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

def choose (x : Domain I) := Function.invFun (embed I) x

theorem embed_choose (x : Domain I) : embed I (choose x) = x :=
  Function.invFun_eq ((embed_onto I) x)

def Same (I : G.Tick → Prop) (j : Subtype I) (x y : Name) : Prop :=
  ∀ t : Subtype I, t ≤ j → trace I x t = trace I y t

theorem prefix_all (h : G.Closed) (hc : G.Cut I) (j : Subtype I) (x y : Name)
    (hs : Same I j x y) :
    ∀ᶠ i in U, ∀ hi : coord j.val i < G.size i,
      trunc (G.word x i) (coord j.val i+1) hi = trunc (G.word y i) _ hi := by
  have hp := agree_prefix h hc x y false j
    (fun t ht => hs t (ht.elim (fun e => e.le) And.right))
  exact hp.mono fun _ hh hi => trunc_eq hi hh

theorem prefix_list (h : G.Closed) (hc : G.Cut I) (j : Subtype I) (xs ys : List Name)
    (hs : List.Forall₂ (Same I j) xs ys) :
    ∀ᶠ i in U, ∀ hi : coord j.val i < G.size i,
      xs.map (fun w => trunc (G.word w i) (coord j.val i+1) hi) =
      ys.map (fun w => trunc (G.word w i) (coord j.val i+1) hi) := by
  induction hs with
  | nil => exact Eventually.of_forall fun _ _ => rfl
  | cons hxy _ ih =>
    apply ((prefix_all h hc j _ _ hxy).and ih).mono
    rintro i ⟨hx,ht⟩ hi
    exact congrArg₂ List.cons (hx hi) (ht hi)

theorem causal_output (h : G.Closed) (hc : G.Cut I) (p x y x' y' : Name)
    (zs us : List Name) (j : Subtype I) (hx : Same I j x x') (hy : Same I j y y')
    (hz : List.Forall₂ (Same I j) zs us) :
    trace I (result p x y zs) j = trace I (result p x' y' us) j := by
  obtain ⟨i,hi,h1,h2,h3,h4,h5⟩ := ((inside hc j).and ((prefix_all h hc j _ _ hx).and
    ((prefix_all h hc j _ _ hy).and ((prefix_list h hc j _ _ hz).and
      ((G.digit_eq (result p x y zs) j.val).and (G.digit_eq (result p x' y' us) j.val)))))).exists
  apply h4.symm.trans
  apply Eq.trans _ h5
  rw [h.out,h.out,readBit,readBit,dite_eq_left hi,dite_eq_left hi]
  let f := fun w : Word (G.size i) => trunc w (coord j.val i+1) hi
  have eq (l : ℕ) :
      f ((zs.map fun w => G.word w i).getD l (zero _)) =
      f ((us.map fun w => G.word w i).getD l (zero _)) := by
    rw [← getD_map f,← getD_map f,List.map_map,List.map_map]
    exact congrArg (fun v => v.getD l (f (zero _))) (h3 hi)
  unfold output
  dsimp only
  rw [h1 hi,h2 hi]
  exact congrArg (G.tab p i ⟨_,hi⟩ _ _) (funext fun l => eq l.val)

def respond (a : Name) (x : Domain I) := embed I (answer a (choose x))
def table (p : Name) (x y : Domain I) (zs : List (Domain I)) :=
  embed I (result p (choose x) (choose y) (zs.map choose))

theorem actual_reply (h : G.Closed) (hc : G.Cut I) (a x : Name) :
    respond a (embed I x) = embed I (answer a x) := by
  apply Subtype.ext
  funext j
  apply causal_reply h hc
  intro t _
  exact congrFun (congrArg Subtype.val (embed_choose (embed I x))) t

theorem actual_output (h : G.Closed) (hc : G.Cut I) (p x y : Name) (zs : List Name) :
    table p (embed I x) (embed I y) (zs.map (embed I)) = embed I (result p x y zs) := by
  apply Subtype.ext
  funext j
  have he (w : Name) : Same I j (choose (embed I w)) w :=
    fun t _ => congrFun (congrArg Subtype.val (embed_choose (embed I w))) t
  apply causal_output h hc _ _ _ _ _ _ _ _ (he x) (he y)
  induction zs with
  | nil => exact .nil
  | cons z zs ih => exact .cons (he z) ih

def Often (w : Domain I) : Prop :=
  ∀ t : Subtype I, ∃ j : Subtype I, t ≤ j ∧ w.val j = true

theorem often_iff (I : G.Tick → Prop) (w : Name) :
    Often (embed I w) ↔ Recurrent I G.digit w := by
  constructor
  · intro h t ht
    obtain ⟨j,hj,hb⟩ := h ⟨t,ht⟩
    exact ⟨j.val,j.property,hj,hb⟩
  · intro h t
    obtain ⟨j,hj,hjt,hb⟩ := h t.val t.property
    exact ⟨⟨j,hj⟩,hjt,hb⟩

def Game (p : Name) (x y : Domain I) : Prop :=
  Alt d true (fun zs => Often (table p x y zs))

def Causal (b : Bool) (f : Domain I → Domain I) : Prop :=
  ∀ x y j, (∀ t, visible b t j → x.val t = y.val t) → (f x).val j = (f y).val j

def Won (p : Name) (b : Bool) (f : Domain I → Domain I) : Prop :=
  Causal b f ∧ ∀ w, (if b then Game p (f w) w else Game p w (f w)) ↔ b = true

theorem actual_game (h : G.Closed) (hc : G.Cut I) (p x y : Name) :
    Game p (embed I x) (embed I y) ↔
      Alt d true (fun zs => Recurrent I G.digit (result p x y zs)) := by
  symm
  apply alt_map (embed_onto I)
  intro zs
  rw [actual_output h hc, often_iff]

theorem actual_win (h : G.Closed) (hc : G.Cut I) (hd : DeterminedOn G.launch G.digit I)
    (p : Name) : ∃ a, Won (I := I) p (G.side a) (respond a) := by
  obtain ⟨a,ha⟩ := hd p
  refine ⟨a,?_,?_⟩
  · intro x y j he
    apply causal_reply h hc
    intro t ht
    exact (congrFun (congrArg Subtype.val (embed_choose x)) t).trans
      ((he t ht).trans (congrFun (congrArg Subtype.val (embed_choose y)) t).symm)
  · intro v
    obtain ⟨w,rfl⟩ := embed_onto I v
    rw [actual_reply h hc]
    have hr (zs : List Name) :
        Recurrent I G.digit ((G.launch p a w).out zs) ↔
          Recurrent I G.digit (if G.side a then result p (answer a w) w zs
                             else result p w (answer a w) zs) := by
      have he : ∀ᶠ i in U, G.word ((G.launch p a w).out zs) i =
          G.word (if G.side a then result p (answer a w) w zs
                             else result p w (answer a w) zs) i := by
        have ag : ∀ᶠ i in U, (G.pol a i).side = G.side a := agrees _
        apply ag.mono
        intro i hi
        have eq : G.word ((G.launch p a w).out zs) i =
            (register (G.tab p i) (G.pol a i) (G.word w i)).out (zs.map fun z => G.word z i) := by
          simp only [launch,word,tab,pol,eval,List.map_cons,op,List.map_map,Function.comp_def]
        rw [eq]
        split <;> rename_i hb <;> simp only [h.out,h.reply,register,hi,hb,Bool.false_eq_true,↓reduceIte]
      have e (j : G.Tick) : G.digit ((G.launch p a w).out zs) j =
          G.digit (if G.side a then result p (answer a w) w zs
                   else result p w (answer a w) zs) j := by
        obtain ⟨i,hi,hx,hy⟩ := (he.and ((G.digit_eq _ j).and (G.digit_eq _ j))).exists
        rw [hi] at hx
        exact hx.symm.trans hy
      simp only [Recurrent,e]
    have hp := ha w
    change (Alt d true (fun zs => Recurrent I G.digit ((G.launch p a w).out zs)) ↔
      G.side a = true) at hp
    simp only [hr] at hp
    split <;> rename_i b <;> simp only [b,↓reduceIte,actual_game h hc] at hp ⊢ <;> exact hp


/-- Every named game in one countable domain is determined there. A
policy may depend on the game, while the cut and word domain may not. -/
def Realized (G : Family d) : Prop :=
  ∃ I : G.Tick → Prop, G.Cut I ∧
    (∀ j : Subtype I, ∃ w : Domain I, ∀ t, w.val t = true ↔ t = j) ∧
    (∀ p : Name, ∃ a, Won (I := I) p (G.side a) (respond a))

theorem realize (h : ∀ i, q d (i+1) (G.size i)) : G.enrich.Realized := by
  obtain ⟨I,hc,hd⟩ := G.enrich.transfer h
  refine ⟨I,hc,?_,actual_win G.enriched hc hd⟩
  intro j
  exact ⟨embed I (.app 12 [rep j.val]),singleton_spec G.enriched hc j⟩

theorem extensional_lower (h : Qd d) :
    ∃ N : ℕ → ℕ, (∀ i, i+1 < N i ∧ q d (i+1) (N i)) ∧
      ∀ extra, (Family.enrich (d := d) ⟨N,extra⟩).Realized := by
  have hh (i : ℕ) := h (i+1) (Nat.succ_pos i)
  obtain ⟨N,hN⟩ := Classical.skolem.mp hh
  exact ⟨N,hN,fun extra => realize (G := ⟨N,extra⟩) fun i => (hN i).2⟩

end Family
end
end Replay.Product
