module
public import Replay.WMeasureRank

@[expose] public section

/-! Derive a uniform, k-complete ultrafilter in the ambient set model.
All subsets and all families below are internal. In particular the
intersection argument is valid for a nonstandard length i in k. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
variable {D : Type} {R : D → D → Prop} {A k a t u v m j d l U : D}

/-- A proper uniform ultrafilter. The last clause says that any subset
of k containing the intersection of a family in U of length i < k
belongs to U. This includes the empty family and upward closure. -/
structure Measure (R : D → D → Prop) (k U : D) : Prop where
  subsets : ∀ x, R x U → SubsetOf R x k
  whole : R k U
  unbounded : ∀ x, R x U → ∀ i, R i k → ∃ y, R y x ∧ R i y
  decides : ∀ x y, SubsetOf R x k → SubsetOf R y k →
    (∀ z, R z k → R z x ∨ R z y) → R x U ∨ R y U
  complete : ∀ i, R i k → ∀ f, FunTo R f i U → ∀ x, SubsetOf R x k →
    (∀ z, R z k → (∀ b, R b i → ∃ y, App R f b y ∧ R z y) → R z x) → R x U

def Measurable (R : D → D → Prop) (k : D) :=
  Card R k ∧ (∃ o, Omega R o ∧ R o k) ∧ ∃ U, Measure R k U

namespace Segment
variable {φ : Points R u → Points R m}
variable (S : Segment R A k a t u v m j φ)
include S

/-- The critical point itself, seen as an element of the target. -/
def seed : Points R m := ⟨k,S.target _ (φ ⟨k,S.critical⟩).property _ S.moves.1⟩

theorem maps_mem (x y : Points R u) :
    R x.val y.val ↔ R (φ x).val (φ y).val :=
  S.elementary (.mem 0 1) (fun n => if n = 0 then x else y)

theorem maps_app (f x y : Points R u) :
    App (induced R u) f x y ↔ App (induced R m) (φ f) (φ x) (φ y) := by
  let σ : ℕ → Points R u := fun n => if n = 0 then f else if n = 1 then x else y
  have e := S.elementary (app 0 1 2 3) σ
  rw [app_eval _ _ (by decide) (by decide) (by decide),
    app_eval _ _ (by decide) (by decide) (by decide)] at e
  exact e

/-- Separation on the full internal power set, using the set graph j
as a parameter. No set of external assignments enters the definition. -/
theorem derived (Z : Sets.Axioms R) :
    ∃ U, (∀ x, R x U → SubsetOf R x k) ∧
      ∀ x : Points R u, SubsetOf R x.val k → (R x.val U ↔ R k (φ x).val) := by
  obtain ⟨p,hp⟩ := Z.power k
  let test := exP fun y => conj (app 1 0 y) (mem 2 y)
  let σ : ℕ → D := fun n => if n = 1 then j else k
  obtain ⟨b,hb⟩ := Z.separate (test 3) σ p
  have eb (x : D) : R x b ↔ SubsetOf R x k ∧ ∃ y, App R j x y ∧ R k y := by
    rw [hb,hp]
    simp (disch := omega) only [test,exP_eval,conj_eval,app_eval,mem_eval,
      assign_same,assign_lt]
    rfl
  refine ⟨b,fun x hx => ((eb x).mp hx).1,fun x hx => ?_⟩
  rw [eb]
  constructor
  · rintro ⟨_,y,hy,ky⟩
    rwa [S.graph.1.unique (S.represents x) hy]
  exact fun h => ⟨hx,_,S.represents x,h⟩

theorem cofinal (x : Points R u) (hx : R k (φ x).val) (i : D) (hi : R i k) :
    ∃ y, R y x.val ∧ R i y := by
  obtain ⟨hu,e⟩ := S.fixes i hi
  let b : Points R u := ⟨i,hu⟩
  let σ : ℕ → Points R u := fun n => if n = 0 then x else b
  have h := S.elementary (exP (fun y => conj (mem y 0) (mem 1 y)) 2) σ
  simp (disch := omega) only [exP_eval,conj_eval,mem_eval,assign_same,assign_lt] at h
  have he : induced R m (φ b) S.seed := by
    change R (φ ⟨i,hu⟩).val k
    rwa [e]
  obtain ⟨y,hy,iy⟩ := h.mpr ⟨S.seed,hx,he⟩
  exact ⟨y.val,hy,iy⟩

theorem binary (x y : Points R u) (cover : ∀ z, R z k → R z x.val ∨ R z y.val) :
    R k (φ x).val ∨ R k (φ y).val := by
  let c : Points R u := ⟨k,S.critical⟩
  let σ : ℕ → Points R u := fun n => if n = 0 then c else if n = 1 then x else y
  have h := S.elementary (allP (fun z => imp (mem z 0) (disj (mem z 1) (mem z 2))) 3) σ
  simp (disch := omega) only [allP_eval,imp_eval,disj_eval,mem_eval,assign_same,assign_lt] at h
  exact h.mp (fun z hz => cover z.val hz) S.seed S.moves.1

/-- Reflect the assertion about the intersection forward, and test it
at k. All indices in the image length are fixed. -/
theorem intersection (Z : Sets.Axioms R) (ok : Ordinal R k)
    (i f x : Points R u) (ik : R i.val k)
    (all : ∀ b, R b i.val → ∃ y : Points R u, App R f.val b y.val ∧ R k (φ y).val)
    (cover : ∀ z, R z k →
      (∀ b, R b i.val → ∃ y, App R f.val b y ∧ R z y) → R z x.val) :
    R k (φ x).val := by
  let c : Points R u := ⟨k,S.critical⟩
  let σ : ℕ → Points R u := fun n =>
    if n = 0 then c else if n = 1 then i else if n = 2 then f else x
  let test := allP fun z => imp (mem z 0)
    (imp (allP fun b => imp (mem b 1)
      (exP fun y => conj (app 2 b y) (mem z y))) (mem z 3))
  have h := S.elementary (test 4) σ
  simp (disch := omega) only [test,allP_eval,imp_eval,mem_eval,exP_eval,
    conj_eval,app_eval,assign_same,assign_lt] at h
  refine h.mp (fun z hz hh => ?_) S.seed S.moves.1 ?_
  · apply cover z.val hz
    intro b hb
    let p : Points R u := ⟨b,S.source.transitive Z _ i.property _ hb⟩
    obtain ⟨y,hy,zy⟩ := hh p hb
    exact ⟨y.val,(induced_app (S.source.transitive Z) f p y).mp hy,zy⟩
  intro b hb
  obtain ⟨_,ei⟩ := S.fixes i.val ik
  change R b.val (φ i).val at hb
  have e : (φ i).val = i.val := ei
  rw [e] at hb
  obtain ⟨hu,eb⟩ := S.fixes b.val (ok.1 _ ik _ hb)
  let p : Points R u := ⟨b.val,hu⟩
  have ep : φ p = b := Subtype.ext eb
  obtain ⟨y,hy,ky⟩ := all _ hb
  refine ⟨φ y,?_,ky⟩
  change App (induced R m) (φ f) b (φ y)
  rw [← ep]
  exact (S.maps_app f p y).mp ((induced_app (S.source.transitive Z) f p y).mpr hy)

theorem measure (Z : Sets.Axioms R) (hd : LimitOrd R d) (kd : R k d)
    (ld : Level R d l) (dt : R d t) : ∃ U, Measure R k U := by
  obtain ⟨U,sub,hU⟩ := S.derived Z
  have inside (x : D) (hx : SubsetOf R x k) : R x u :=
    S.source.subset_mem Z S.critical hx
  refine ⟨U,sub,?_,?_,?_,?_⟩
  · exact (hU ⟨k,S.critical⟩ (fun _ h => h)).mpr S.moves.1
  · intro x hx
    let p : Points R u := ⟨x,inside x (sub x hx)⟩
    exact S.cofinal p ((hU p (sub x hx)).mp hx)
  · intro x y hx hy cover
    let p : Points R u := ⟨x,inside x hx⟩
    let q : Points R u := ⟨y,inside y hy⟩
    exact (S.binary p q cover).imp (hU p hx).mpr (hU q hy).mpr
  intro i ik f hf x hx cover
  let p : Points R u := ⟨i,S.source.transitive Z _ S.critical _ ik⟩
  let F : Points R u := ⟨f,ld.mono Z S.source (S.source.1.1 _ dt) _
    (family_inside Z hd kd ld ik hf sub)⟩
  let q : Points R u := ⟨x,inside x hx⟩
  apply (hU q hx).mpr
  refine S.intersection Z (hd.1.mem kd) p F q ik ?_ cover
  intro b hb
  obtain ⟨y,hy,_⟩ := hf.1.2 b hb
  have yu := hf.2 b y hy
  let r : Points R u := ⟨y,inside y (sub y yu)⟩
  exact ⟨r,hy,(hU r (sub y yu)).mp yu⟩

end Segment
end Replay.Refutation.Hilbert.W
