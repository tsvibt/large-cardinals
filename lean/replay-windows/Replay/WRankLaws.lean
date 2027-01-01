module
public import Replay.WRank
public import Replay.RefSetTheory

@[expose] public section

/-! Internal rank recursion. Arguments using Foundation below take a
minimal element of a set obtained by Separation. This applies in an
externally ill-founded model, where Lean induction on membership
would be unavailable. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W

variable {D : Type} {R : D → D → Prop} {x y z a b i j f h d u v : D}

private theorem first_mem (p : Pair R x y z) (t : D) (ht : R t z) : R x t := by
  obtain ⟨m,n,l,r,e⟩ := p
  rcases (e _).mp ht with rfl|rfl
  · exact (l _).mpr (.inl rfl)
  · exact (r _).mpr (.inl rfl)

private theorem second_mem (p : Pair R x y z) : ∃ t, R t z ∧ R y t := by
  obtain ⟨m,n,_,r,e⟩ := p
  exact ⟨n,(e _).mpr (.inr rfl),(r _).mpr (.inr rfl)⟩

private theorem components (p : Pair R x y z) (w : D) (hw : ∃ t, R t z ∧ R w t) :
    w = x ∨ w = y := by
  obtain ⟨m,n,l,r,e⟩ := p
  obtain ⟨t,ht,hw⟩ := hw
  rcases (e _).mp ht with rfl|rfl
  · exact .inl (((l _).mp hw).elim id id)
  · exact (r _).mp hw

/-- Injectivity of the two coordinates works without distinctness assumptions. -/
theorem Pair.inj (p : Pair R x y z) (q : Pair R a b z) : x = a ∧ y = b := by
  have l : x = a := by
    obtain ⟨m,n,s,_,e⟩ := q
    exact ((s _).mp (first_mem p m ((e _).mpr (.inl rfl)))).elim id id
  have r := components q y (second_mem p)
  have t := components p b (second_mem q)
  grind

theorem FunOn.dom (p : FunOn R f a) (q : App R f x y) : R x a := by
  obtain ⟨z,hz,e⟩ := q
  obtain ⟨t,ht,u,g⟩ := p.1 _ hz
  exact (g.inj e).1 ▸ ht

theorem FunOn.unique (p : FunOn R f a) (u : App R f x y) (v : App R f x z) :
    y = z := (p.2 _ (p.dom u)).unique u v

theorem Ordinal.mem (p : Ordinal R a) (hx : R x a) : Ordinal R x := by
  refine ⟨(p.2 _ hx).1, fun y hy => ?_⟩
  obtain ⟨l,r⟩ := p.2 y (p.1 x hx y hy)
  exact ⟨l, fun z hz => r z (p.1 x hx z hz)⟩

theorem Successor.self (p : Successor R a b) : R a b := (p a).mpr (.inr rfl)

theorem Successor.inc (p : Successor R a b) : SubsetOf R a b :=
  fun x hx => (p x).mpr (.inl hx)

theorem Successor.transitive (p : Successor R a b) (t : TransitiveSet R a) :
    TransitiveSet R b := by
  intro x hx y hy
  apply p.inc
  rcases (p x).mp hx with h|rfl
  · exact t x h y hy
  · exact hy

variable (Z : Sets.Axioms R)
include Z

theorem mem_irrefl (a : D) : ¬ R a a := by
  intro h
  obtain ⟨s,e⟩ := Z.pairing a a
  have hs := (e _).mpr (Or.inl (rfl : a = a))
  obtain ⟨w,hw,n⟩ := Z.foundation s ⟨a,hs⟩
  have : w = a := ((e _).mp hw).elim id id
  subst w
  exact n _ h hs

theorem pair_exists (x y : D) : ∃ z, Pair R x y z := by
  obtain ⟨m,l⟩ := Z.pairing x x
  obtain ⟨n,r⟩ := Z.pairing x y
  obtain ⟨z,e⟩ := Z.pairing m n
  exact ⟨z,m,n,l,r,e⟩

theorem successor_exists (a : D) : ∃ d, Successor R a d := by
  obtain ⟨t,ht⟩ := Z.pairing a a
  obtain ⟨p,hp⟩ := Z.pairing a t
  obtain ⟨d,e⟩ := Z.union p
  refine ⟨d,fun x => (e x).trans ?_⟩
  simp only [hp]
  constructor
  · rintro ⟨_,rfl|rfl,h⟩
    · exact .inl h
    · exact .inr (((ht x).mp h).elim id id)
  · rintro (h|rfl)
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr rfl,(ht _).mpr (.inl rfl)⟩

/-- Induction for a formula on a transitive set. -/
theorem internal_induction (t : TransitiveSet R d) (P : D → Prop)
    (p : Form) (s : ℕ → D) (ep : ∀ x, p.eval R (assign s 0 x) ↔ P x)
    (step : ∀ x, R x d → (∀ y, R y x → P y) → P x) : ∀ x, R x d → P x := by
  obtain ⟨b,hb⟩ := Z.separate (Sets.negF p) s d
  simp only [Sets.negF_eval,ep] at hb
  intro x hx
  by_contra hn
  obtain ⟨w,hw,m⟩ := Z.foundation b ⟨x,(hb _).mpr ⟨hx,hn⟩⟩
  obtain ⟨hwd,no⟩ := (hb _).mp hw
  apply no
  apply step w hwd
  intro y hy
  by_contra ny
  exact m y hy ((hb _).mpr ⟨t _ hwd _ hy,ny⟩)

theorem Hierarchy.agree (t : TransitiveSet R d)
    (p : Hierarchy R h d) (q : Hierarchy R f d) :
    ∀ i, R i d → ∀ x y, App R h i x → App R f i y → x = y := by
  let agree := allP fun x => allP fun y =>
    imp (app 1 0 x) (imp (app 2 0 y) (eqv x y))
  let s := fun i : ℕ => if i = 1 then h else f
  refine internal_induction Z t _ (agree 3) s ?_ ?_
  · intro i
    simp (disch := omega) only [agree,allP_eval,imp_eval,app_eval,eqv_eval,assign_same,assign_lt]
    rfl
  intro i hi ih x y hx hy
  apply Z.ext
  intro z
  rw [p.2 _ hi _ hx, q.2 _ hi _ hy]
  constructor
  · rintro ⟨j,hj,u,hu,e⟩
    obtain ⟨v,hv,_⟩ := q.1.2 _ (t _ hi _ hj)
    exact ⟨j,hj,v,hv,ih _ hj _ _ hu hv ▸ e⟩
  rintro ⟨j,hj,v,hv,e⟩
  obtain ⟨u,hu,_⟩ := p.1.2 _ (t _ hi _ hj)
  exact ⟨j,hj,u,hu,(ih _ hj _ _ hu hv).symm ▸ e⟩

theorem Level.unique (p : Level R a x) (q : Level R a y) : x = y := by
  obtain ⟨t,d,s,h,r,u⟩ := p
  obtain ⟨_,e,c,f,l,v⟩ := q
  have ed := Z.ext d e fun z => (s z).trans (c z).symm
  subst e
  exact r.agree Z (s.transitive t.1) l a s.self _ _ u v

/-- Restrict a given recursive graph to a transitive initial segment. -/
theorem Hierarchy.restrict (p : Hierarchy R h d) (t : TransitiveSet R a)
    (le : SubsetOf R a d) :
    ∃ g, Hierarchy R g a ∧ ∀ i x, R i a → App R h i x → App R g i x := by
  let test := exP fun i => conj (mem i 1) (exP fun x => pair i x 0)
  let s := fun _ : ℕ => a
  obtain ⟨g,e⟩ := Z.separate (test 2) s h
  have eg (z : D) : R z g ↔ R z h ∧ ∃ i, R i a ∧ ∃ x, Pair R i x z := by
    rw [e]
    simp (disch := omega) only [test,exP_eval,conj_eval,mem_eval,pair_eval,assign_same,assign_lt]
    rfl
  have up (i x : D) (u : App R g i x) : App R h i x := by
    obtain ⟨z,hz,q⟩ := u
    exact ⟨z,((eg z).mp hz).1,q⟩
  have down (i x : D) (hi : R i a) (u : App R h i x) : App R g i x := by
    obtain ⟨z,hz,q⟩ := u
    exact ⟨z,(eg z).mpr ⟨hz,i,hi,x,q⟩,q⟩
  refine ⟨g,⟨⟨fun z hz => ((eg z).mp hz).2,?_⟩,?_⟩,down⟩
  · intro i hi
    obtain ⟨x,hx,m⟩ := p.1.2 _ (le _ hi)
    exact ⟨x,down _ _ hi hx,fun y hy => m y (up _ _ hy)⟩
  intro i hi x hx y
  rw [p.2 _ (le _ hi) _ (up _ _ hx)]
  constructor
  · rintro ⟨j,hj,z,hz,l⟩
    exact ⟨j,hj,z,down _ _ (t _ hi _ hj) hz,l⟩
  rintro ⟨j,hj,z,hz,l⟩
  exact ⟨j,hj,z,up _ _ hz,l⟩

theorem Level.recursion (p : Level R a b) (x : D) :
    R x b ↔ ∃ j, R j a ∧ ∃ u, Level R j u ∧ SubsetOf R x u := by
  obtain ⟨ord,d,s,h,q,v⟩ := p
  have prev (j : D) (hj : R j a) (u : D) (hu : App R h j u) : Level R j u := by
    obtain ⟨e,k⟩ := successor_exists Z j
    have t := ord.mem hj
    have le : SubsetOf R e d := by
      intro i hi
      apply s.inc
      rcases (k i).mp hi with l|rfl
      · exact ord.1 _ hj _ l
      · exact hj
    obtain ⟨g,r,m⟩ := q.restrict Z (k.transitive t.1) le
    exact ⟨t,e,k,g,r,m _ _ k.self hu⟩
  rw [q.2 a s.self b v]
  constructor
  · rintro ⟨j,hj,u,hu,l⟩
    exact ⟨j,hj,u,prev _ hj _ hu,l⟩
  rintro ⟨j,hj,u,hu,l⟩
  obtain ⟨w,hw,_⟩ := q.1.2 _ (s.inc _ hj)
  exact ⟨j,hj,w,hw,hu.unique Z (prev _ hj _ hw) ▸ l⟩

theorem Level.mono (p : Level R a x) (q : Level R b y) (e : SubsetOf R a b) :
    SubsetOf R x y := by
  intro z hz
  obtain ⟨j,hj,u,hu,l⟩ := (p.recursion Z _).mp hz
  exact (q.recursion Z _).mpr ⟨j,e _ hj,u,hu,l⟩

theorem Level.zero (p : Level R a x) (e : EmptySet R a) : EmptySet R x := by
  intro z hz
  obtain ⟨j,hj,_⟩ := (p.recursion Z _).mp hz
  exact e j hj

theorem Level.successor (p : Level R a x) (q : Level R b y) (e : Successor R a b) :
    Power R x y := by
  intro z
  rw [q.recursion Z]
  constructor
  · rintro ⟨j,hj,u,hu,l⟩
    rcases (e j).mp hj with h|rfl
    · exact fun w hw => hu.mono Z p (p.1.1 _ h) w (l _ hw)
    · exact hu.unique Z p ▸ l
  exact fun h => ⟨a,e.self,x,p,h⟩


/-- Collection followed by Separation gives a set of witnesses
with no unrelated elements. -/
private theorem collect_exact (a : D) (P : D → D → Prop) (form test : Form) (s : ℕ → D)
    (ep : ∀ x y, form.eval R (assign (assign s 0 x) 1 y) ↔ P x y)
    (es : ∀ y, test.eval R (assign s 0 y) ↔ ∃ x, R x a ∧ P x y)
    (total : ∀ x, R x a → ∃ y, P x y) :
    ∃ b, (∀ x, R x a → ∃ y, R y b ∧ P x y) ∧ (∀ y, R y b → ∃ x, R x a ∧ P x y) := by
  obtain ⟨c,hc⟩ := Z.collect form s a (by simpa only [ep] using total)
  obtain ⟨b,hb⟩ := Z.separate test s c
  simp only [ep] at hc
  simp only [es] at hb
  refine ⟨b,?_,fun y hy => ((hb _).mp hy).2⟩
  intro x hx
  obtain ⟨y,hy,q⟩ := hc x hx
  exact ⟨y,(hb y).mpr ⟨hy,x,hx,q⟩,q⟩

/-- The union of the power sets of the earlier levels. -/
private theorem next_value (a : D) (ih : ∀ j, R j a → ∃ u, Level R j u) :
    ∃ b, ∀ x, R x b ↔ ∃ j, R j a ∧ ∃ u, Level R j u ∧ SubsetOf R x u := by
  let P := fun i y => ∃ u, Level R i u ∧ Power R u y
  let T := fun i y => exP fun u => conj (level i u) (power u y)
  let test := exP fun i => conj (mem i 2) (T i 0)
  have total (i : D) (hi : R i a) : ∃ y, P i y := by
    obtain ⟨u,q⟩ := ih i hi
    obtain ⟨y,e⟩ := Z.power u
    exact ⟨y,u,q,e⟩
  have col := collect_exact Z a P (T 0 1 3) (test 3) (fun _ => a)
  have ep (i y : D) : (T 0 1 3).eval R (assign (assign (fun _ => a) 0 i) 1 y) ↔ P i y := by
    simp (disch := omega) only [T,P,exP_eval,conj_eval,level_eval,power_eval,assign_same,assign_lt]
  have es (y : D) :
      (test 3).eval R (assign (fun _ => a) 0 y) ↔ ∃ i, R i a ∧ P i y := by
    simp (disch := omega) only [test,T,P,exP_eval,conj_eval,mem_eval,level_eval,power_eval,
      assign_same,assign_lt]
    rfl
  obtain ⟨c,wit,ok⟩ := col ep es total
  obtain ⟨b,hb⟩ := Z.union c
  refine ⟨b,fun x => (hb x).trans ?_⟩
  constructor
  · rintro ⟨y,hy,hx⟩
    obtain ⟨i,hi,u,q,e⟩ := ok y hy
    exact ⟨i,hi,u,q,(e _).mp hx⟩
  rintro ⟨i,hi,u,q,l⟩
  obtain ⟨y,hy,v,r,e⟩ := wit _ hi
  exact ⟨y,hy,(e _).mpr (q.unique Z r ▸ l)⟩

/-- Build the graph of a definable single-valued relation by collecting
ordered pairs. No choice of a graph outside the model is used. -/
private theorem graph_exists (d : D) (P : D → D → Prop)
    (form test : Form) (s : ℕ → D)
    (ep : ∀ i p, form.eval R (assign (assign s 0 i) 1 p) ↔ ∃ x, P i x ∧ Pair R i x p)
    (es : ∀ p, test.eval R (assign s 0 p) ↔ ∃ i, R i d ∧ ∃ x, P i x ∧ Pair R i x p)
    (total : ∀ i, R i d → ∃ x, P i x)
    (unique : ∀ i x y, P i x → P i y → x = y) :
    ∃ h, FunOn R h d ∧ ∀ i, R i d → ∀ x, App R h i x ↔ P i x := by
  have w (i : D) (hi : R i d) : ∃ p x, P i x ∧ Pair R i x p := by
    obtain ⟨x,hx⟩ := total i hi
    obtain ⟨p,v⟩ := pair_exists Z i x
    exact ⟨p,x,hx,v⟩
  obtain ⟨h,wit,ok⟩ := collect_exact Z d (fun i p => ∃ x, P i x ∧ Pair R i x p)
    form test s ep es w
  have eq (i : D) (hi : R i d) (x : D) : App R h i x ↔ P i x := by
    constructor
    · rintro ⟨p,hp,q⟩
      obtain ⟨j,_,y,v,t⟩ := ok _ hp
      obtain ⟨rfl,rfl⟩ := t.inj q
      exact v
    intro hx
    obtain ⟨p,hp,y,v,t⟩ := wit _ hi
    exact ⟨p,hp,unique _ _ _ v hx ▸ t⟩
  refine ⟨h,⟨?_,?_⟩,eq⟩
  · intro p hp
    obtain ⟨i,hi,x,_,v⟩ := ok p hp
    exact ⟨i,hi,x,v⟩
  intro i hi
  obtain ⟨x,hx⟩ := total i hi
  exact ⟨x,(eq _ hi _).mpr hx,fun y hy => unique _ _ _ ((eq _ hi _).mp hy) hx⟩

private theorem level_step (ha : Ordinal R a)
    (ih : ∀ j, R j a → ∃ u, Level R j u) : ∃ b, Level R a b := by
  obtain ⟨d,k⟩ := successor_exists Z a
  obtain ⟨b,hb⟩ := next_value Z a ih
  let P := fun i x => (R i a ∧ Level R i x) ∨ (i = a ∧ x = b)
  let T := fun i p => exP fun x =>
    conj (disj (conj (mem i 2) (level i x)) (conj (eqv i 2) (eqv x 3))) (pair i x p)
  let test := exP fun i => conj (mem i 4) (T i 0)
  let s := fun i : ℕ => if i = 2 then a else if i = 3 then b else d
  have total (i : D) (hi : R i d) : ∃ x, P i x := by
    rcases (k _).mp hi with l|rfl
    · obtain ⟨x,hx⟩ := ih _ l
      exact ⟨x,.inl ⟨l,hx⟩⟩
    exact ⟨b,.inr ⟨rfl,rfl⟩⟩
  have unique (i x y : D) (hx : P i x) (hy : P i y) : x = y := by
    rcases hx with ⟨l,v⟩|⟨e,hx⟩ <;> rcases hy with ⟨m,w⟩|⟨t,hy⟩
    · exact v.unique Z w
    · exact (mem_irrefl Z a (t ▸ l)).elim
    · exact (mem_irrefl Z a (e ▸ m)).elim
    · exact hx.trans hy.symm
  have ep (i p : D) : (T 0 1 5).eval R (assign (assign s 0 i) 1 p) ↔
      ∃ x, P i x ∧ Pair R i x p := by
    simp (disch := omega) only [T,P,exP_eval,conj_eval,disj_eval,mem_eval,level_eval,
      eqv_eval,pair_eval,assign_same,assign_lt]
    rfl
  have es (p : D) : (test 5).eval R (assign s 0 p) ↔
      ∃ i, R i d ∧ ∃ x, P i x ∧ Pair R i x p := by
    simp (disch := omega) only [test,T,P,exP_eval,conj_eval,disj_eval,mem_eval,level_eval,
      eqv_eval,pair_eval,assign_same,assign_lt]
    rfl
  obtain ⟨h,funH,e⟩ := graph_exists Z d P (T 0 1 5) (test 5) s ep es total unique
  refine ⟨b,ha,d,k,h,⟨funH,?_⟩,(e _ k.self _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro i hi v hv x
  have reci : R x v ↔ ∃ j, R j i ∧ ∃ u, Level R j u ∧ SubsetOf R x u := by
    rcases (e _ hi _).mp hv with ⟨_,hiv⟩|⟨rfl,rfl⟩
    · exact hiv.recursion Z x
    · exact hb x
  refine reci.trans (exists_congr fun j => and_congr_right fun hj => ?_)
  have l : R j a := by
    rcases (k _).mp hi with m|rfl
    · exact ha.1 _ m _ hj
    · exact hj
  refine exists_congr fun u => and_congr_left fun _ => ?_
  rw [e _ (k.inc _ l)]
  refine ⟨fun q => .inl ⟨l,q⟩,?_⟩
  rintro (⟨_,q⟩|⟨rfl,_⟩)
  · exact q
  · exact (mem_irrefl Z _ l).elim

/-- Every ordinal in the structure has exactly one rank level there. -/
theorem level_exists_unique (ha : Ordinal R a) : ∃! v, Level R a v := by
  obtain ⟨d,k⟩ := successor_exists Z a
  have step (i : D) (hi : R i d) (ih : ∀ j, R j i → ∃ u, Level R j u) :
      ∃ v, Level R i v := by
    apply level_step Z _ ih
    rcases (k _).mp hi with m|rfl
    · exact ha.mem m
    · exact ha
  have ep (i : D) :
      (exP (fun x => level 0 x) 1).eval R (assign (fun _ => a) 0 i) ↔ ∃ v, Level R i v := by
    simp (disch := omega) only [exP_eval,level_eval,assign_same,assign_lt]
  obtain ⟨v,p⟩ := internal_induction Z (k.transitive ha.1) _
    (exP (fun x => level 0 x) 1) (fun _ => a) ep step _ k.self
  exact ⟨v,p,fun _ q => q.unique Z p⟩

theorem Level.limit (p : Level R a v) (l : LimitOrd R a) (x : D) :
    R x v ↔ ∃ i, R i a ∧ ∃ u, Level R i u ∧ R x u := by
  constructor
  · intro hx
    obtain ⟨j,hj,b,hb,sub⟩ := (p.recursion Z x).mp hx
    obtain ⟨i,hi,e⟩ := l.2.2 _ hj
    obtain ⟨u,hu,_⟩ := level_exists_unique Z (p.1.mem hi)
    exact ⟨i,hi,u,hu,(hu.recursion Z x).mpr ⟨j,e,b,hb,sub⟩⟩
  rintro ⟨i,hi,u,hu,m⟩
  exact hu.mono Z p (p.1.1 _ hi) x m


/-- A transitive subset of an ordinal is either the whole ordinal
or its initial segment cut off by the least missing element. -/
theorem Ordinal.subset_cases (p : Ordinal R b) (t : TransitiveSet R a)
    (le : SubsetOf R a b) : R a b ∨ a = b := by
  by_cases e : a = b
  · exact .inr e
  have m : ∃ y, R y b ∧ ¬ R y a := by
    by_contra! h
    exact e (Z.ext a b fun x => ⟨le x,h x⟩)
  obtain ⟨c,hc⟩ := Z.separate (.imp (.mem 0 1) .bot) (fun _ => a) b
  have ec (y : D) : R y c ↔ R y b ∧ ¬ R y a := hc _
  obtain ⟨w,hw⟩ := m
  obtain ⟨z,hz,minimal⟩ := Z.foundation c ⟨w,(ec _).mpr hw⟩
  obtain ⟨zb,za⟩ := (ec z).mp hz
  have az : a = z := by
    apply Z.ext
    intro x
    constructor
    · intro ha
      rcases (p.2 _ (le _ ha)).2 _ zb with h|rfl|h
      · exact h
      · exact (za ha).elim
      · exact (za (t _ ha _ h)).elim
    intro h
    by_contra bad
    exact minimal _ h ((ec _).mpr ⟨p.1 _ zb _ h,bad⟩)
  exact .inl (az.symm ▸ zb)

theorem Level.transitive (p : Level R a x) : TransitiveSet R x := by
  intro y hy z hz
  obtain ⟨j,hj,u,hu,l⟩ := (p.recursion Z _).mp hy
  exact hu.mono Z p (p.1.1 _ hj) _ (l _ hz)

theorem Level.mem (p : Level R a x) (q : Level R b y) (e : R a b) : R x y :=
  (q.recursion Z _).mpr ⟨a,e,x,p,fun _ h => h⟩

/-- The ordinals of V_a are precisely the elements of a. The induction
predicate refers only to internal sets and is available to Separation. -/
theorem Level.ordinals (p : Level R a v) (q : Ordinal R b) : R b v ↔ R b a := by
  obtain ⟨d,k⟩ := successor_exists Z a
  let P := fun i => ∀ w, Level R i w → ∀ x, Ordinal R x → (R x w ↔ R x i)
  let F := allP fun w => imp (level 0 w) (allP fun x =>
    imp (ordinal x) (iffP (W.mem x w) (W.mem x 0)))
  have ep (i : D) : (F 1).eval R (assign (fun _ => a) 0 i) ↔ P i := by
    simp (disch := omega) only [F,P,allP_eval,imp_eval,level_eval,ordinal_eval,iffP_eval,
      mem_eval,assign_same,assign_lt]
  have step (i : D) (_ : R i d) (ih : ∀ j, R j i → P j) : P i := by
    intro w hw x hx
    rw [hw.recursion Z]
    constructor
    · rintro ⟨j,hj,u,hu,l⟩
      have le : SubsetOf R x j := fun y hy =>
        (ih _ hj _ hu y (hx.mem hy)).mp (l y hy)
      rcases hu.1.subset_cases Z hx.1 le with m|rfl
      · exact hw.1.1 _ hj _ m
      · exact hj
    intro hi
    obtain ⟨u,hu,_⟩ := level_exists_unique Z hx
    exact ⟨x,hi,u,hu,fun y hy => (ih _ hi _ hu y (hx.mem hy)).mpr hy⟩
  exact internal_induction Z (k.transitive p.1.1) P (F 1) (fun _ => a) ep step _ k.self v p b q

end Replay.Refutation.Hilbert.W
