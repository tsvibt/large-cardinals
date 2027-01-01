module
public import Replay.WSeedPoint

@[expose] public section

/-! Completeness over a whole lower level, and a uniform rank bound
for well-founded relations on words from any alphabet in that level. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W.SeedImage
open Filter Hom Hom.Descent

variable {D I V Y : Type} {R : D → D → Prop} {d l k u b : D} {μ : Ultrafilter V}

theorem constant_of_complete (h : Intersects I μ) (f : V → I) :
    ∃ j, ∀ᶠ w in μ.toFilter, f w = j := by
  by_contra bad
  have avoid (j : I) : ∀ᶠ w in μ.toFilter, ¬f w = j :=
    Ultrafilter.eventually_not.mpr (fun hj => bad ⟨j,hj⟩)
  obtain ⟨w,hw⟩ := (h (fun j w => ¬f w = j) avoid).exists
  exact hw (f w) rfl

theorem complete_of_constant (h : ∀ f : V → I, ∃ j, ∀ᶠ w in μ.toFilter, f w = j) :
    Intersects I μ := by
  intro E he
  by_cases someI : Nonempty I
  · obtain ⟨i⟩ := someI
    have pick (w : V) : ∃ x, E x w → ∀ y, E y w := by
      by_cases hw : ∀ y, E y w
      · exact ⟨i,fun _ => hw⟩
      obtain ⟨x,hx⟩ := not_forall.mp hw
      exact ⟨x,fun e => (hx e).elim⟩
    obtain ⟨f,hf⟩ := Classical.skolem.mp pick
    obtain ⟨x,hx⟩ := h f
    exact (hx.and (he x)).mono fun w hw => hf w (by rw [hw.1]; exact hw.2)
  exact Eventually.of_forall fun _ i => (someI ⟨i⟩).elim

theorem complete_of_inj (h : Intersects I μ) (e : Y → I) (inj : Function.Injective e) :
    Intersects Y μ := by
  apply complete_of_constant
  intro f
  obtain ⟨_,h0⟩ := constant_of_complete h (e ∘ f)
  obtain ⟨a,ha⟩ := h0.exists
  exact ⟨f a,h0.mono fun _ hw => inj (hw.trans ha.symm)⟩

/-- Almost all chosen sets have subsets in the same earlier level.
Their membership bits there are then simultaneously constant. -/
theorem level_complete (M : FullRank R) (ok : Ordinal R k)
    (all : ∀ i, R i k → Intersects (Points R i) μ) :
    ∀ i, R i k → ∀ v, Level R i v → Intersects (Points R v) μ := by
  intro i
  induction i using M.wellFounded.induction with
  | h i ih =>
    intro ik v li
    apply complete_of_constant
    intro f
    have earlier (w : V) : ∃ a : Points R i, ∃ s, Level R a.val s ∧
        SubsetOf R (f w).val s := by
      obtain ⟨a,ai,s,ls,h⟩ := (li.recursion M.axioms _).mp (f w).property
      exact ⟨⟨a,ai⟩,s,ls,h⟩
    obtain ⟨a,ha⟩ := Classical.skolem.mp earlier
    obtain ⟨r,hr⟩ := constant_of_complete (all i ik) a
    obtain ⟨s,ls,_⟩ := level_exists_unique M.axioms (li.1.mem r.property)
    have sub : ∀ᶠ w in μ.toFilter, SubsetOf R (f w).val s := by
      refine hr.mono fun w hw => ?_
      obtain ⟨t,lt,h⟩ := ha w
      rw [hw] at lt
      rwa [← lt.unique M.axioms ls]
    have prev := ih r.val r.property (ok.1 _ ik _ r.property) s ls
    let bits := fun (x : Points R s) w =>
      R x.val (f w).val ↔ ∀ᶠ y in μ.toFilter, R x.val (f y).val
    have fixed (x : Points R s) : ∀ᶠ w in μ.toFilter, bits x w := by
      by_cases hx : ∀ᶠ y in μ.toFilter, R x.val (f y).val
      · exact hx.mono fun _ h => ⟨fun _ => hx,fun _ => h⟩
      exact (Ultrafilter.eventually_not.mpr hx).mono fun _ h =>
        ⟨fun a => (h a).elim,fun a => (hx a).elim⟩
    have fine := sub.and (prev bits fixed)
    obtain ⟨c,hc⟩ := fine.exists
    refine ⟨f c,fine.mono fun w hw => Subtype.ext (M.axioms.ext _ _ fun x => ?_)⟩
    constructor
    · intro hx
      let y : Points R s := ⟨x,hw.1 x hx⟩
      exact (hc.2 y).mpr ((hw.2 y).mp hx)
    intro hx
    let y : Points R s := ⟨x,hc.1 x hx⟩
    exact (hw.2 y).mpr ((hc.2 y).mp hx)

theorem fixed_list [Nonempty Y] (cc : Intersects ℕ μ) (h : Intersects Y μ)
    (f : V → List Y) : ∃ z, ∀ᶠ w in μ.toFilter, f w = z := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨n,hn⟩ := constant_nat cc (fun w => (f w).length)
  induction n generalizing f with
  | zero =>
    exact ⟨[],hn.mono fun _ e => List.length_eq_zero_iff.mp e⟩
  | succ n ih =>
    let first := fun w => (f w).headD y₀
    obtain ⟨a,ha⟩ := constant_of_complete h first
    obtain ⟨t,ht⟩ := ih (fun w => (f w).tail) (hn.mono fun w e => by
      rw [List.length_tail,e,Nat.succ_sub_one])
    refine ⟨a :: t,((hn.and ha).and ht).mono ?_⟩
    rintro w ⟨⟨len,head⟩,tail⟩
    rw [← head,← tail]
    unfold first
    cases e : f w with
    | nil => rw [e] at len; exact (Nat.succ_ne_zero _ len.symm).elim
    | cons => rfl

theorem nodes_complete [Nonempty Y] (cc : Intersects ℕ μ) (h : Intersects Y μ) :
    Intersects (Node Y) μ := by
  apply complete_of_constant
  intro f
  obtain ⟨a,ha⟩ := fixed_list cc cc (fun w => (f w).1)
  obtain ⟨b,hb⟩ := fixed_list cc h (fun w => (f w).2)
  exact ⟨(a,b),(ha.and hb).mono fun _ e => Prod.ext e.1 e.2⟩

/-- A measurable bounds any family indexed by the nodes whenever
its measure admits the corresponding intersections. -/
theorem coding_of_bounds (base : Points R k)
    (upper : ∀ f : Node Y → Points R k, ∃ z : Points R k, ∀ w, R (f w).val z.val) :
    Nonempty (Coding R Y k) := by
  classical
  have solve (r : Node Y → Node Y → Prop) (wf : WellFounded r) :
      ∃ f : Node Y → Points R k, ∀ x y, r x y → R (f x).val (f y).val := by
    let fill := fun (y : Node Y) (prev : ∀ x, r x y → Points R k) (x : Node Y) =>
      if h : r x y then prev x h else base
    let step := fun (y : Node Y) (prev : ∀ x, r x y → Points R k) =>
      Classical.choose (upper (fill y prev))
    let f : Node Y → Points R k := wf.fix (C := fun _ => Points R k) step
    refine ⟨f,?_⟩
    intro x y hxy
    have eq : f y = step y (fun z _ => f z) :=
      wf.fix_eq (C := fun _ => Points R k) step y
    rw [eq]
    have e := Classical.choose_spec (upper (fill y (fun z _ => f z))) x
    have hx : fill y (fun z _ => f z) x = f x := dite_eq_left hxy
    rw [hx] at e
    exact e
  exact ⟨⟨fun r wf x => (Classical.choose (solve r wf) x).val,
    fun r wf x => (Classical.choose (solve r wf) x).property,
    fun r wf => Classical.choose_spec (solve r wf)⟩⟩

theorem measurable_coding [Nonempty Y] (M : FullRank R) (mk : Measurable R k)
    {i : D} (ik : R i k) (li : Level R i u) (e : Y → Points R u)
    (inj : Function.Injective e) : Nonempty (Coding R Y k) := by
  obtain ⟨card,⟨o,ho,ok⟩,U,m⟩ := mk
  obtain ⟨ν,hν⟩ := m.external M ho ok
  have all (a) (ak : R a k) : Intersects (Points R a) ν := by
    intro E h
    exact (hν _).mpr (m.meet M ak E (fun j => (hν _).mp (h j)))
  obtain ⟨g,hg⟩ := ho.injection M.axioms
  have cc := complete_of_inj (all o ok) g hg
  have small := level_complete M card.1 all i ik u li
  have nodes := nodes_complete cc (complete_of_inj small e inj)
  refine coding_of_bounds ⟨o,ok⟩ ?_
  intro f
  have tail (x : Node Y) : ∀ᶠ z in ν.toFilter, R (f x).val z := by
    apply (hν _).mpr
    rcases m.choose M (fun z => R (f x).val z) with h|⟨X,hX,h⟩
    · exact h
    obtain ⟨y,hy,hxy⟩ := m.unbounded _ hX _ (f x).property
    exact (h _ hy hxy).elim
  have inside : ∀ᶠ z in ν.toFilter, R z k :=
    (hν _).mpr ⟨k,m.whole,fun _ hx => hx⟩
  obtain ⟨z,hz,h⟩ := (inside.and (nodes (fun x z => R (f x).val z) tail)).exists
  exact ⟨⟨z,hz⟩,h⟩

/-- All well-founded relations on nodes over this alphabet admit
ranks bounded by the same measurable, chosen above any threshold. -/
theorem bounded_ranks [Nonempty Y] (M : FullRank R) (wd : Woodin R d)
    (ld : Level R d l) (bl : R b l) (e : Y → Points R b) (inj : Function.Injective e)
    {a : D} (ad : R a d) :
    ∃ k, R a k ∧ R k d ∧ Measurable R k ∧ Nonempty (Coding R Y k) := by
  obtain ⟨i,id',s,li,sub⟩ := (ld.recursion M.axioms b).mp bl
  obtain ⟨c,cd,ic,ac⟩ := higher_strength wd.2.1 id' ad
  obtain ⟨k,ck,kd,mk⟩ := wd.measurable_above M.axioms cd
  have up := (ld.1.mem kd).1 _ ck
  let f : Y → Points R s := fun y => ⟨(e y).val,sub _ (e y).property⟩
  refine ⟨k,up _ ac,kd,mk,measurable_coding M mk (up _ ic) li f ?_⟩
  intro x y h
  have eq := congrArg Subtype.val h
  exact inj (Subtype.ext eq)

end Replay.Refutation.Hilbert.W.SeedImage
