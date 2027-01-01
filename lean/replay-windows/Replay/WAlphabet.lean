module
public import Replay.WBoundedRanks
public import Replay.WFiniteTypes
public import Replay.ComparisonUpper

@[expose] public section

/-! The alphabets needed by the RW proof can stay in one upper
level. Codes for the words and for all functions on them belong to
the support universe by fullness. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
open Filter Hom Hom.Descent Hom.Comparison

variable {D X Y : Type} {R : D → D → Prop} {d l k a : D}

/-- An injection into the elements of some set in the given level. -/
def Fits (R : D → D → Prop) (l : D) (X : Type) : Prop :=
  ∃ b, R b l ∧ ∃ e : X → Points R b, Function.Injective e

namespace Fits

theorem pre (h : Fits R l Y) (f : X → Y) (inj : Function.Injective f) : Fits R l X := by
  obtain ⟨b,bl,e,he⟩ := h
  exact ⟨b,bl,e ∘ f,he.comp inj⟩

theorem option (h : Fits R l X) (Z : Sets.Axioms R) (lim : LimitOrd R d)
    (ld : Level R d l) : Fits R l (Option X) := by
  obtain ⟨b,bl,e,inj⟩ := h
  obtain ⟨i,id',s,li,bs⟩ := (ld.limit Z lim _).mp bl
  let g : Option X → Points R s
    | none => ⟨b,bs⟩
    | some x => ⟨(e x).val,li.transitive Z _ bs _ (e x).property⟩
  refine ⟨s,li.mem Z ld id',g,?_⟩
  intro x y eq
  have v := congrArg Subtype.val eq
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      have t : b = (e y).val := v
      have hy := (e y).property
      rw [← t] at hy
      exact (mem_irrefl Z b hy).elim
  | some x =>
    cases y with
    | none =>
      have t : (e x).val = b := v
      have hx := (e x).property
      rw [t] at hx
      exact (mem_irrefl Z b hx).elim
    | some y => exact congrArg some (inj (Subtype.ext v))

theorem arrow [Nonempty X] (h : Fits R l X) (q : Fits R l Y)
    (M : FullRank R) (wd : Woodin R d) (ld : Level R d l) : Fits R l (X → Y) := by
  classical
  let Z := M.axioms
  obtain ⟨b,bl,e,he⟩ := h
  obtain ⟨c,cl,g,hg⟩ := q
  obtain ⟨i,id',s,li,bs⟩ := (ld.limit Z wd.2.1 _).mp bl
  obtain ⟨j,jd,t,lj,ct⟩ := (ld.limit Z wd.2.1 _).mp cl
  obtain ⟨r,rd,ir,jr⟩ := higher_strength wd.2.1 id' jd
  obtain ⟨n,rn,nd,lim⟩ := wd.limit_above Z rd
  obtain ⟨w,lw,_⟩ := level_exists_unique Z lim.1
  have bw := li.mono Z lw (lim.1.1 _ (lim.1.1 _ rn _ ir)) _ bs
  have cw := lj.mono Z lw (lim.1.1 _ (lim.1.1 _ rn _ jr)) _ ct
  have enc (f : X → Y) : ∃ F : Points R w, FunTo R F.val b c ∧
      ∀ x, App R F.val (e x).val (g (f x)).val := by
    obtain ⟨G,hG,atG⟩ := M.graph b c (fun z => (g (f (Function.invFun e z))).val)
      (fun z => (g (f (Function.invFun e z))).property)
    refine ⟨⟨G,SeedImage.graph_bound Z lim lw bw cw hG⟩,hG,?_⟩
    intro x
    have a := atG (e x)
    rw [Function.leftInverse_invFun he x] at a
    exact a
  obtain ⟨E,hE⟩ := Classical.skolem.mp enc
  refine ⟨w,lw.mem Z ld nd,E,?_⟩
  intro f f' eq
  funext x
  have atX := (hE f').2 x
  rw [← eq] at atX
  exact hg (Subtype.ext ((hE f).1.1.unique ((hE f).2 x) atX))

theorem lists (h : Fits R l X) (M : FullRank R) (wd : Woodin R d) (ld : Level R d l) :
    Fits R l (List X) := by
  obtain ⟨o,ho,od⟩ := wd.2.2.1
  obtain ⟨e,inj⟩ := ho.injection M.axioms
  have nat : Fits R l ℕ := ⟨o,(ld.ordinals M.axioms (ld.1.mem od)).mpr od,e,inj⟩
  refine (nat.arrow (h.option M.axioms wd.2.1 ld) M wd ld).pre
    (fun (xs : List X) (i : ℕ) => xs[i]?) ?_
  exact fun xs ys eq => List.ext_getElem? (fun i => congrFun eq i)

theorem labels (h : Fits R l X) (q : Fits R l Y) (M : FullRank R)
    (wd : Woodin R d) (ld : Level R d l) : Fits R l (Hom.Comparison.Label X Y) :=
  (h.lists M wd ld).arrow q M wd ld

end Fits

/-- Restrict the alphabet of the original measurable construction
to the members of k. This avoids using the entire ambient domain. -/
theorem Measurable.small_seed (mk : Measurable R k) (M : FullRank R) (ak : R a k) :
    Nonempty (Seed (Points R a) (Points R k)) := by
  classical
  obtain ⟨_,⟨o,ho,ok⟩,U,m⟩ := mk
  obtain ⟨μ,hm⟩ := m.external M ho ok
  have all (i) (ik : R i k) : Intersects (Points R i) μ := by
    intro E h
    exact (hm _).mpr (m.meet M ik E (fun j => (hm _).mp (h j)))
  obtain ⟨g,hg⟩ := ho.injection M.axioms
  have cc := SeedImage.complete_of_inj (all o ok) g hg
  let q := fun x => if h : R x k then (⟨x,h⟩ : Points R k) else ⟨o,ok⟩
  have push {I : Type} (h : Intersects I μ) : Intersects I (μ.map q) :=
    fun E he => h (fun i x => E i (q x)) he
  refine ⟨⟨μ.map q,push cc,push (all _ ak),fun x y => R x.val y.val,
    InvImage.wf (fun x : Points R k => x.val) M.wellFounded,?_⟩⟩
  change ∀ᶠ x in μ.toFilter, ∀ᶠ y in μ.toFilter, R (q x).val (q y).val
  apply Eventually.of_forall
  intro x
  apply (hm _).mpr
  rcases m.choose M (fun y => R (q x).val y) with ⟨X,hX,h⟩|⟨X,hX,h⟩
  · refine ⟨X,hX,fun y hy => ?_⟩
    have yk := m.subsets X hX y hy
    have eq : (q y).val = y := by simp only [q,dite_eq_left yk]
    change R (q x).val (q y).val
    rw [eq]
    exact h y hy
  obtain ⟨y,hy,xy⟩ := m.unbounded _ hX _ (q x).property
  exact (h _ hy xy).elim

end Replay.Refutation.Hilbert.W
