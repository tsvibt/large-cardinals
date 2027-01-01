module
public import Replay.AmbientUpper
public import Replay.ReverseProduct

@[expose] public section

/-! Transport of an internal measure to external sets. Fullness is
used on a bounded set of ordered pairs as well as on the cardinal
itself. Well-foundedness is used for the descent in the tower. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
open Filter Hom
variable {D : Type} {R : D → D → Prop} {k U a o : D}

theorem FullRank.graph (M : FullRank R) (a b : D)
    (g : Points R a → D) (hg : ∀ i, R (g i) b) :
    ∃ f, FunTo R f a b ∧ ∀ i : Points R a, App R f i.val (g i) := by
  obtain ⟨t,ht⟩ := M.axioms.pairing a b
  obtain ⟨v,hv⟩ := M.axioms.union t
  obtain ⟨p,hp⟩ := M.axioms.power v
  obtain ⟨q,hq⟩ := M.axioms.power p
  have inside (i : Points R a) (z : D) (hz : Pair R i.val (g i) z) : R z q := by
    have l := (hv i.val).mpr ⟨a,(ht a).mpr (.inl rfl),i.property⟩
    have r := (hv (g i)).mpr ⟨b,(ht b).mpr (.inr rfl),hg i⟩
    obtain ⟨u,w,hu,hw,e⟩ := hz
    apply (hq z).mpr
    intro x hx
    apply (hp x).mpr
    intro y hy
    rcases (e x).mp hx with rfl|rfl
    · rcases (hu y).mp hy with rfl|rfl <;> exact l
    rcases (hw y).mp hy with rfl|rfl
    · exact l
    exact r
  obtain ⟨f,hf⟩ := M.full q (fun z => ∃ i : Points R a, Pair R i.val (g i) z)
  have eq (i : Points R a) (y : D) (h : App R f i.val y) : y = g i := by
    obtain ⟨z,hz,hp'⟩ := h
    obtain ⟨j,hj⟩ := ((hf z).mp hz).2
    obtain ⟨e,e'⟩ := hp'.inj hj
    exact e'.trans (congrArg g (Subtype.ext e).symm)
  have atIndex (i : Points R a) : App R f i.val (g i) := by
    obtain ⟨z,hz⟩ := pair_exists M.axioms i.val (g i)
    exact ⟨z,(hf z).mpr ⟨inside i z hz,i,hz⟩,hz⟩
  have dom (z : D) (hz : R z f) : ∃ x, R x a ∧ ∃ y, Pair R x y z := by
    obtain ⟨i,hi⟩ := ((hf z).mp hz).2
    exact ⟨_,i.property,_,hi⟩
  have funOn' : FunOn R f a :=
    ⟨dom,fun x hx => ⟨_,atIndex ⟨x,hx⟩,fun y hy => eq ⟨x,hx⟩ y hy⟩⟩
  refine ⟨f,⟨funOn',?_⟩,atIndex⟩
  intro x y hy
  let i : Points R a := ⟨x,funOn'.dom hy⟩
  rw [eq i y hy]
  exact hg i

/-- There are enough internal indices even without an identification
of the model's omega with Lean's natural numbers. -/
theorem Omega.injection (ho : Omega R o) (Z : Sets.Axioms R) :
    ∃ f : ℕ → Points R o, Function.Injective f := by
  obtain ⟨z,hz⟩ : ∃ z, R z o := by
    by_contra! e
    exact ho.1.2.1 e
  have next (x : Points R o) : ∃ y : Points R o, R x.val y.val := by
    obtain ⟨y,hy,hxy⟩ := ho.1.2.2 x.val x.property
    exact ⟨⟨y,hy⟩,hxy⟩
  obtain ⟨g,hg⟩ := Classical.skolem.mp next
  let f : ℕ → Points R o := Nat.rec (motive := fun _ => Points R o) ⟨z,hz⟩ (fun _ x => g x)
  have up (i j : ℕ) (h : i < j) : R (f i).val (f j).val := by
    induction j with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ j ih =>
      have e : R (f j).val (f (j+1)).val := hg _
      by_cases hj : i = j
      · subst i; exact e
      exact (ho.1.1.2 _ (f (j+1)).property).1 _ e _ (ih (by omega))
  refine ⟨f,?_⟩
  intro i j e
  rcases Nat.lt_trichotomy i j with h|h|h
  · have l := up i j h
    rw [e] at l
    exact (mem_irrefl Z _ l).elim
  · exact h
  have l := up j i h
  rw [e] at l
  exact (mem_irrefl Z _ l).elim

namespace Measure

def Big (R : D → D → Prop) (U : D) (E : D → Prop) :=
  ∃ X, R X U ∧ ∀ x, R x X → E x

variable (m : Measure R k U) (M : FullRank R)
include m M

theorem meet (ha : R a k) (E : Points R a → D → Prop)
    (h : ∀ i, Big R U (E i)) : Big R U (fun x => ∀ i, E i x) := by
  unfold Big at h
  obtain ⟨g,hg⟩ := Classical.skolem.mp h
  obtain ⟨f,hf,e⟩ := M.graph a U g (fun i => (hg i).1)
  obtain ⟨b,hb⟩ := M.full k (fun x => ∀ i, E i x)
  refine ⟨b,m.complete a ha f hf b (fun x hx => ((hb x).mp hx).1) ?_,
    fun x hx => ((hb x).mp hx).2⟩
  intro x hx all
  apply (hb x).mpr
  refine ⟨hx,fun i => ?_⟩
  obtain ⟨y,hy,xy⟩ := all _ i.property
  rw [hf.1.unique hy (e i)] at xy
  exact (hg i).2 _ xy

theorem choose (E : D → Prop) : Big R U E ∨ Big R U (fun x => ¬E x) := by
  obtain ⟨a,ha⟩ := M.full k E
  obtain ⟨b,hb⟩ := M.full k (fun x => ¬E x)
  have cover (x : D) (h : R x k) : R x a ∨ R x b :=
    (Classical.em (E x)).imp (fun e => (ha x).mpr ⟨h,e⟩) (fun e => (hb x).mpr ⟨h,e⟩)
  exact (m.decides a b (fun x h => ((ha x).mp h).1) (fun x h => ((hb x).mp h).1)
    cover).imp (fun h => ⟨a,h,fun x hx => ((ha x).mp hx).2⟩)
      (fun h => ⟨b,h,fun x hx => ((hb x).mp hx).2⟩)

theorem external (ho : Omega R o) (ok : R o k) :
    ∃ μ : Ultrafilter D, ∀ E : D → Prop, (∀ᶠ x in μ.toFilter, E x) ↔ Big R U E := by
  classical
  obtain ⟨f,hf⟩ := ho.injection M.axioms
  have both (E F : D → Prop) (he : Big R U E) (hf' : Big R U F) :
      Big R U (fun x => E x ∧ F x) := by
    let G := fun i => if i = f 0 then E else F
    have hG (i) : Big R U (G i) := by unfold G; split <;> assumption
    obtain ⟨X,hX,h⟩ := m.meet M ok G hG
    have ne : f 1 ≠ f 0 := fun e => Nat.one_ne_zero (hf e)
    exact ⟨X,hX,fun x hx => ⟨by simpa [G] using h x hx (f 0),
      by simpa [G,ne] using h x hx (f 1)⟩⟩
  let L : Filter D := {
    sets := {s | Big R U (fun x => x ∈ s)}
    univ_sets := ⟨k,m.whole,fun _ _ => trivial⟩
    sets_of_superset := by
      rintro s t ⟨X,hX,h⟩ st
      exact ⟨X,hX,fun x hx => st (h x hx)⟩
    inter_sets := by
      intro s t h g
      exact both (fun x => x ∈ s) (fun x => x ∈ t) h g
  }
  have dichotomy (s : Set D) : sᶜ ∉ L ↔ s ∈ L := by
    constructor
    · intro h
      exact (m.choose M (fun x => x ∈ s)).resolve_right h
    intro hs hn
    obtain ⟨X,hX,h⟩ := both (fun x => x ∈ s) (fun x => x ∉ s) hs hn
    obtain ⟨y,hy,_⟩ := m.unbounded _ hX o ok
    exact (h y hy).2 (h y hy).1
  exact ⟨Ultrafilter.ofComplNotMemIff L dichotomy,fun _ => Iff.rfl⟩

end Measure

/-- The alphabet can be the ambient domain. The measure is concentrated
on k and its tail above any member of k has full measure. -/
theorem Measurable.seed (mk : Measurable R k) (M : FullRank R) (ak : R a k) :
    Nonempty (Seed (Points R a) D) := by
  obtain ⟨_,⟨o,ho,ok⟩,U,m⟩ := mk
  obtain ⟨μ,hμ⟩ := m.external M ho ok
  have all (i) (hi : R i k) : Intersects (Points R i) μ := by
    intro E h
    exact (hμ _).mpr (m.meet M hi E (fun j => (hμ _).mp (h j)))
  obtain ⟨f,hf⟩ := ho.injection M.axioms
  have cc : Intersects ℕ μ := by
    intro E h
    let G := fun (i : Points R o) x => ∀ j, f j = i → E j x
    have big (i) : ∀ᶠ x in μ.toFilter, G i x := by
      by_cases e : ∃ j, f j = i
      · obtain ⟨j,rfl⟩ := e
        exact (h j).mono fun x hx l eq => by rw [hf eq]; exact hx
      exact Eventually.of_forall fun _ l eq => (e ⟨l,eq⟩).elim
    exact (all o ok G big).mono fun _ hx j => hx (f j) j rfl
  refine ⟨⟨μ,cc,all a ak,R,M.wellFounded,?_⟩⟩
  apply (hμ _).mpr
  refine ⟨k,m.whole,fun b hb => (hμ _).mpr ?_⟩
  rcases m.choose M (fun x => R b x) with h|⟨X,hX,h⟩
  · exact h
  obtain ⟨y,hy,by'⟩ := m.unbounded _ hX b hb
  exact (h _ hy by').elim

end Replay.Refutation.Hilbert.W
