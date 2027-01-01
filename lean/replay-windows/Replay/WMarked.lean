module
public import Replay.WMeasurables

@[expose] public section

/-! Demand a critical point above a prescribed bound without losing
the predicate for which the point must be strong. This takes place in
the membership structure, with no fullness or external well-foundedness. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
variable {D : Type} {R : D → D → Prop} {A C k a t u v m j d b l x y z : D}

/-- A Kuratowski pair cannot be an ordinal. Its first coordinate is
in both members and hence, by transitivity, would belong to itself. -/
theorem pair_not_ordinal (Z : Sets.Axioms R) (h : Pair R x y z) (o : Ordinal R z) : False := by
  obtain ⟨p,q,e,f,g⟩ := h
  have xp := (e x).mpr (.inl rfl)
  have xq := (f x).mpr (.inl rfl)
  have xz := o.1 p ((g p).mpr (.inl rfl)) x xp
  rcases (g x).mp xz with eq|eq
  · exact mem_irrefl Z x (eq.symm ▸ xp)
  exact mem_irrefl Z x (eq.symm ▸ xq)

theorem pair_level {i h w : D} (Z : Sets.Axioms R)
    (li : Level R i u) (lh : Level R h w) (la : Level R a v)
    (ih : R i h) (ha : R h a) (xu : R x u) (yu : R y u) (p : Pair R x y z) :
    R z v := by
  obtain ⟨s,q,e,f,g⟩ := p
  exact unordered_inside g la Z ha lh (unordered_inside e lh Z ih li xu xu)
    (unordered_inside f lh Z ih li xu yu)

theorem Level.duplicate (Z : Sets.Axioms R) (ld : Level R d l) (hd : LimitOrd R d)
    (xl : R x l) (p : Pair R x x z) : R z l := by
  obtain ⟨i,id,u,li,xu⟩ := (ld.limit Z hd x).mp xl
  obtain ⟨h,hd',ih⟩ := hd.2.2 _ id
  obtain ⟨w,lh,_⟩ := level_exists_unique Z (ld.1.mem hd')
  exact pair_level Z li lh ld ih hd' xu xu p

structure Marked (R : D → D → Prop) (b A C : D) : Prop where
  marker : R b C
  cases : ∀ z, R z C → z = b ∨ ∃ x, Pair R x x z
  read : ∀ x z, Pair R x x z → (R x A ↔ R z C)

theorem marked_exists (Z : Sets.Axioms R) (ld : Level R d l) (hd : LimitOrd R d)
    (bd : R b d) (sub : SubsetOf R A l) : ∃ C, SubsetOf R C l ∧ Marked R b A C := by
  let test := disj (eqv 0 1) (exP fun i => conj (mem i 2) (pair i i 0))
  let σ := fun i : ℕ => if i = 1 then b else A
  obtain ⟨C,hC⟩ := Z.separate (test 3) σ l
  have e (z : D) : R z C ↔ R z l ∧ (z = b ∨ ∃ x, R x A ∧ Pair R x x z) := by
    rw [hC]
    simp (disch := omega) only [test,disj_eval,eqv_eval,exP_eval,conj_eval,
      mem_eval,pair_eval,assign_same,assign_lt]
    rfl
  have bl := (ld.ordinals Z (ld.1.mem bd)).mpr bd
  refine ⟨C,fun z hz => ((e z).mp hz).1,(e b).mpr ⟨bl,Or.inl rfl⟩,?_,?_⟩
  · intro z hz
    rcases ((e z).mp hz).2 with eq|⟨x,_,p⟩
    · exact Or.inl eq
    exact Or.inr ⟨x,p⟩
  intro x z p
  constructor
  · intro h
    exact (e z).mpr ⟨ld.duplicate Z hd (sub x h) p,Or.inr ⟨x,h,p⟩⟩
  intro hz
  rcases ((e z).mp hz).2 with eq|⟨y,hy,q⟩
  · subst z
    exact (pair_not_ordinal Z p (ld.1.mem bd)).elim
  rwa [(p.inj q).1]

namespace Segment
variable {φ : Points R u → Points R m} (S : Segment R C k a t u v m j φ)
include S

theorem above_marker (Z : Sets.Axioms R) (code : Marked R b A C)
    (ba : R b a) (od : Ordinal R d) (kd : R k d) (ad : R a d) : R b k := by
  have bd := od.1 _ ad _ ba
  have bv := (S.strength.ordinals Z (od.mem bd)).mpr ba
  let c : Points R u := ⟨C,S.parameter⟩
  let p : Points R u := ⟨b,S.source.transitive Z _ S.parameter _ code.marker⟩
  let q : Points R m := ⟨b,S.contains _ bv⟩
  let y : Points R u := ⟨k,S.critical⟩
  let test := allP fun z => imp (mem z 0) (disj (eqv z 1) (exP fun x => pair x x z))
  let σ := fun i : ℕ => if i = 0 then c else p
  have e := S.elementary (test 2) σ
  simp (disch := omega) only [test,allP_eval,imp_eval,mem_eval,disj_eval,eqv_eval,
    exP_eval,pair_eval,assign_same,assign_lt] at e
  have src : ∀ z : Points R u, R z.val C →
      z = p ∨ ∃ x, Pair (induced R u) x x z := by
    intro z hz
    rcases code.cases _ hz with eq|⟨x,hx⟩
    · exact Or.inl (Subtype.ext eq)
    have xu : R x u := by
      obtain ⟨s,_,ex,_,g⟩ := hx
      have su := S.source.transitive Z _ z.property s ((g s).mpr (.inl rfl))
      exact S.source.transitive Z s su x ((ex x).mpr (.inl rfl))
    let a' : Points R u := ⟨x,xu⟩
    exact Or.inr ⟨a',(induced_pair (S.source.transitive Z) a' a' z).mpr hx⟩
  have fixed : q = φ p := by
    rcases e.mp src q ((S.agreement b bv).mp code.marker) with eq|⟨x,hx⟩
    · exact eq
    exact (pair_not_ordinal Z ((induced_pair S.target x x q).mp hx) (od.mem bd)).elim
  have eb : (φ p).val = b := congrArg Subtype.val fixed.symm
  have lt : R b (φ y).val := S.image_ordinal.1 _ S.above _ ba
  rcases (od.2 _ bd).2 _ kd with bk|eq|kb
  · exact bk
  · have same : p = y := Subtype.ext eq
    rw [same] at eb
    rw [eb] at lt
    exact (mem_irrefl Z b lt).elim
  have gt := (S.maps_mem y p).mp kb
  rw [eb] at gt
  exact (mem_irrefl Z _ (S.image_ordinal.1 _ lt _ gt)).elim

/-- Two levels of spare strength allow decoding the original predicate
at every point of the requested rank, all with the very same embedding. -/
theorem decode {i h w s : D} (Z : Sets.Axioms R) (code : Marked R b A C)
    (au : R A u) (li : Level R i s) (lh : Level R h w)
    (ih : R i h) (ha : R h a) : Segment R A k i t u s m j φ := by
  let c : Points R u := ⟨C,S.parameter⟩
  let p : Points R u := ⟨A,au⟩
  let test := allP fun x => allP fun z => imp (pair x x z) (iffP (mem x 0) (mem z 1))
  let σ := fun n : ℕ => if n = 0 then p else c
  have e := S.elementary (test 2) σ
  simp (disch := omega) only [test,allP_eval,imp_eval,pair_eval,iffP_eval,mem_eval,
    assign_same,assign_lt] at e
  have src : ∀ x z : Points R u, Pair (induced R u) x x z → (R x.val A ↔ R z.val C) :=
    fun x z h => code.read _ _ ((induced_pair (S.source.transitive Z) x x z).mp h)
  have ia := S.strength.1.1 _ ha _ ih
  have sub := li.mono Z S.strength (S.strength.1.1 _ ia)
  refine ⟨S.source,li,S.target,fun x hx => S.contains x (sub x hx),S.graph,
    S.represents,S.injective,S.elementary,S.fixes,S.critical,S.image_ordinal,S.moves,
    S.image_ordinal.1 _ S.above _ ia,au,?_⟩
  intro x hx
  obtain ⟨z,pairXZ⟩ := pair_exists Z x x
  have zv := pair_level Z li lh S.strength ih ha hx hx pairXZ
  let x' : Points R m := ⟨x,S.contains x (sub x hx)⟩
  let z' : Points R m := ⟨z,S.contains z zv⟩
  have transfer : R x (φ p).val ↔ R z (φ c).val :=
    e.mp src x' z' ((induced_pair S.target x' x' z').mpr pairXZ)
  exact (code.read x z pairXZ).trans ((S.agreement z zv).trans transfer.symm)

end Segment

/-- In particular the cofinal supply of measurable critical points can
be chosen strong for a *specified* predicate. The same point works at
all required strengths and source heights. -/
theorem Woodin.segments_above (wd : Woodin R d) (Z : Sets.Axioms R)
    (ld : Level R d l) (sub : SubsetOf R A l) (bd : R b d) :
    ∃ k, R b k ∧ R k d ∧ Measurable R k ∧
      ∀ i, R i d → R k i → ∀ t, Ordinal R t → R d t → HasSegment R A k i t := by
  obtain ⟨C,cl,code⟩ := marked_exists Z ld wd.2.1 bd sub
  obtain ⟨k,kd,card,_,high,allSeg,cof⟩ := wd.segments Z ld cl
  obtain ⟨a,t,ad,_,ba,st,u,v,m,j,φ,S⟩ := cof b bd
  obtain ⟨o,ho,od⟩ := wd.2.2.1
  refine ⟨k,S.above_marker Z code ba ld.1 kd ad,kd,
    ⟨card,⟨o,ho,high o ho od⟩,S.measure Z wd.2.1 kd ld st.self⟩,?_⟩
  intro i hi ki t' ot dt
  obtain ⟨h,hd,ih⟩ := wd.2.1.2.2 _ hi
  obtain ⟨a',ad',ha⟩ := wd.2.1.2.2 _ hd
  have ka := (ld.1.mem ad').1 _ ha _ ((ld.1.mem hd).1 _ ih _ ki)
  obtain ⟨u',_,m',j',ψ,P⟩ := allSeg a' ad' ka t' ot dt
  obtain ⟨s,li,_⟩ := level_exists_unique Z (ld.1.mem hi)
  obtain ⟨w,lh,_⟩ := level_exists_unique Z (ld.1.mem hd)
  have au := P.source.subset_mem Z (ld.mem Z P.source dt) sub
  exact ⟨u',s,m',j',ψ,P.decode Z code au li lh ih ha⟩

end Replay.Refutation.Hilbert.W
