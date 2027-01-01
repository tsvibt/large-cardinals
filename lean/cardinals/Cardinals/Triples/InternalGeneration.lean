module

public import Cardinals.Triples.InternalFinite

/-!
# Finite generation in arbitrary Zermelo models

The operation code m is evaluated at Kuratowski pairs of labels.
Use the least internal closed set, and prove finiteness of its proper rows
by projection to earlier widths. No external tree induction is used.
-/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Internal
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {A e m S G : V}

def mul (m x y : V) : V := m ‘ ⟨x,y⟩ₖ

instance mul_definable : ℒₛₑₜ-function₃[V] mul := by unfold mul; definability

def Closed (e m G : V) : Prop :=
  e ∈ G ∧ ∀ x ∈ G, ∀ y ∈ G, mul m x y ∈ G

instance closed_definable : ℒₛₑₜ-relation₃[V] Closed := by unfold Closed; definability

structure Hull (A e m S G : V) : Prop where
  sub : G ⊆ A
  seeds : S ⊆ G
  closed : Closed e m G
  least : ∀ T : V, T ⊆ A → S ⊆ T → Closed e m T → G ⊆ T

theorem hull_exists (h : Closed e m A) (s : S ⊆ A) : ∃ G, Hull A e m S G := by
  obtain ⟨G,hg⟩ := separation_exists A
    (fun x => ∀ T : V, T ⊆ A → S ⊆ T → Closed e m T → x ∈ T) (by definability)
  have sub : G ⊆ A := fun x hx => ((hg _).mp hx).1
  refine ⟨G,sub,fun x hx => (hg x).mpr ⟨s x hx,fun T _ u _ => u x hx⟩,
    ⟨(hg _).mpr ⟨h.1,fun _ _ _ t => t.1⟩,?_⟩,fun T i j k x hx => ((hg x).mp hx).2 T i j k⟩
  intro x hx y hy
  refine (hg _).mpr ⟨h.2 x (sub x hx) y (sub y hy),?_⟩
  intro T i j k
  exact k.2 x (((hg x).mp hx).2 T i j k) y (((hg y).mp hy).2 T i j k)

/-- Stop descending at e. A finite set closed along all remaining edges
is a simultaneous bound on every path from any of its members. -/
def Cover (e m G C : V) : Prop :=
  Small C ∧ C ⊆ G ∧ ∀ x ∈ C, x ≠ e → ∀ y ∈ G, mul m x y ∈ C

instance cover_definable : ℒₛₑₜ-relation₄[V] Cover := by unfold Cover; definability

theorem cover_many {D : V} (hd : Small D)
    (one : ∀ x ∈ D, ∃ C, Cover e m G C ∧ x ∈ C) :
    ∃ C, Cover e m G C ∧ D ⊆ C := by
  refine hd.collect (Cover e m G) (· ∈ ·) (by definability) (by definability)
    ⟨Small.empty,by simp,by simp⟩ ?_ (fun x _ _ ab hx => ab x hx) one
  rintro X Y ⟨a,b,c⟩ ⟨d,k,f⟩
  refine ⟨a.union d,fun x hx => (mem_union_iff.mp hx).elim (b x) (k x),?_⟩
  intro x hx ne y hy
  exact mem_union_iff.mpr ((mem_union_iff.mp hx).imp
    (fun h => c x h ne y hy) (fun h => f x h ne y hy))

def Child (A e m z x : V) : Prop := x ≠ e ∧ ∃ y ∈ A, z = mul m x y

/-- All induced edges out of a proper label descend in the original tree. -/
abbrev Descends (A e m : V) := IsWellFoundedRel (fun x => x ∈ A) (Child A e m)

def FiniteRows (e m G : V) : Prop :=
  ∀ x ∈ G, x ≠ e → ∃ D : V, Small D ∧ ∀ y ∈ G, mul m x y ∈ D

theorem cover_one (h : Hull A e m S G) (wf : Descends A e m) (rows : FiniteRows e m G) :
    ∀ x ∈ G, ∃ C, Cover e m G C ∧ x ∈ C := by
  obtain ⟨B,hb⟩ := separation_exists G
    (fun x => ¬ ∃ C, Cover e m G C ∧ x ∈ C) (by definability)
  intro z hz
  by_contra bad
  have has : IsNonempty B := ⟨z,(hb z).mpr ⟨hz,bad⟩⟩
  obtain ⟨x,hx,least⟩ := wf.wf B (fun y hy => h.sub y ((hb y).mp hy).1) has
  obtain ⟨xg,no⟩ := (hb x).mp hx
  by_cases ne : x = e
  · subst x
    exact no ⟨{e},⟨Small.singleton e,by simpa using xg,by simp⟩,by simp⟩
  obtain ⟨D,hd,bd⟩ := rows x xg ne
  obtain ⟨Y,hy⟩ := separation_exists D (fun u => ∃ y ∈ G, u = mul m x y) (by definability)
  have sy := hd.subset (S := Y) (fun y h => ((hy _).mp h).1)
  have one : ∀ u ∈ Y, ∃ C, Cover e m G C ∧ u ∈ C := by
    intro u hu
    obtain ⟨_,y,yg,rfl⟩ := (hy u).mp hu
    by_contra n
    exact least _ ((hb _).mpr ⟨h.closed.2 x xg y yg,n⟩) ⟨ne,y,h.sub y yg,rfl⟩
  obtain ⟨C,⟨s,sub,c⟩,incl⟩ := cover_many sy one
  refine no ⟨insert x C,⟨s.add x,?_,?_⟩,by simp⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | t
    · exact xg
    · exact sub _ t
  intro u hu neq v vg
  apply mem_insert.mpr
  right
  rcases mem_insert.mp hu with rfl | t
  · exact incl _ ((hy _).mpr ⟨bd v vg,v,vg,rfl⟩)
  · exact c _ t neq v vg

theorem Hull.finite_of_rows (h : Hull A e m S G) (hs : Small S)
    (unit : ∀ x ∈ A, mul m e x = x)
    (wf : Descends A e m) (rows : FiniteRows e m G) : Small G := by
  have all := cover_one h wf rows
  have sub : insert e S ⊆ G := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact h.closed.1
    · exact h.seeds x hx
  obtain ⟨C,⟨hc,cg,next⟩,start⟩ := cover_many (hs.add e) (fun x hx => all x (sub x hx))
  apply hc.subset
  apply h.least _ (fun x hx => h.sub _ (cg x hx)) (fun x hx => start x (by simp [hx]))
  refine ⟨start e (by simp),?_⟩
  intro x hx y hy
  by_cases he : x = e
  · rwa [he,unit y (h.sub y (cg y hy))]
  exact next _ hx he y (cg y hy)

/-- Every internally finite seed lies inside a finite internal subalgebra. -/
def LocallyFinite (A e m : V) : Prop :=
  ∀ S : V, S ⊆ A → Small S → ∃ T : V, Small T ∧ T ⊆ A ∧ S ⊆ T ∧ Closed e m T

instance fg_definable : ℒₛₑₜ-relation₃[V] LocallyFinite := by
  unfold LocallyFinite
  definability

/-- The projection respects products, while the reply map only has to
recover this particular row. The two maps are internal set parameters. -/
structure Factors (A e m x B u p f : V) : Prop where
  unit : p ‘ e = e
  maps : ∀ y ∈ A, p ‘ y ∈ B
  hom : ∀ y ∈ A, ∀ z ∈ A, p ‘ (mul m y z) = mul u (p ‘ y) (p ‘ z)
  reply : ∀ y ∈ A, mul m x y = f ‘ (p ‘ y)

/-- Bound one row without using finiteness of the generated set. -/
theorem Factors.bound {x B u p f : V} (q : Factors A e m x B u p f)
    (ambient : Closed e m A) (ih : LocallyFinite B e u) (h : Hull A e m S G) (hs : Small S) :
    ∃ D : V, Small D ∧ ∀ y ∈ G, mul m x y ∈ D := by
  obtain ⟨P,hp,im⟩ := hs.map (fun z => p ‘ z) (by definability)
  have sub : P ⊆ B := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := (im z).mp hz
    exact q.maps _ (h.sub y (h.seeds y hy))
  obtain ⟨T,small,_,seeds,closed⟩ := ih P sub hp
  obtain ⟨L,hl⟩ := separation_exists A (fun y => p ‘ y ∈ T) (by definability)
  have incl : G ⊆ L := by
    apply h.least _ (fun y hy => ((hl y).mp hy).1)
    · intro y hy
      exact (hl _).mpr ⟨h.sub y (h.seeds y hy),seeds _ ((im _).mpr ⟨y,hy,rfl⟩)⟩
    refine ⟨(hl e).mpr ⟨h.sub e h.closed.1,by rw [q.unit]; exact closed.1⟩,?_⟩
    intro y hy z hz
    obtain ⟨ya,yt⟩ := (hl _).mp hy
    obtain ⟨za,zt⟩ := (hl _).mp hz
    have yg : mul m y z ∈ A := ambient.2 y ya z za
    exact (hl _).mpr ⟨yg,by rw [q.hom y ya z za]; exact closed.2 _ yt _ zt⟩
  obtain ⟨D,d,hd⟩ := small.map (fun y => f ‘ y) (by definability)
  exact ⟨D,d,fun y hy => (hd _).mpr
    ⟨_,((hl _).mp (incl y hy)).2,q.reply y (h.sub y hy)⟩⟩

/-- Widths are ordered by membership. Well-foundedness in each width is
tested only on sets of the given structure. The unit is shared by all widths. -/
structure Family (I E M e : V) : Prop where
  closed : ∀ i ∈ I, Closed e (M ‘ i) (E ‘ i)
  unit : ∀ i ∈ I, ∀ x ∈ E ‘ i, mul (M ‘ i) e x = x
  descent : ∀ i ∈ I, Descends (E ‘ i) e (M ‘ i)
  factor : ∀ i ∈ I, ∀ x ∈ E ‘ i, x ≠ e → ∃ j ∈ I, j ∈ i ∧
    ∃ p f, Factors (E ‘ i) e (M ‘ i) x (E ‘ j) (M ‘ j) p f

variable {I E M i : V}

theorem Family.finite (a : Family I E M e) (hi : i ∈ I) :
    LocallyFinite (E ‘ i) e (M ‘ i) := by
  obtain ⟨B,hb⟩ := separation_exists I (fun j => ¬ LocallyFinite (E ‘ j) e (M ‘ j))
    (by definability)
  by_contra bad
  have : IsNonempty B := ⟨i,(hb i).mpr ⟨hi,bad⟩⟩
  obtain ⟨t,ht,minimal⟩ := foundation B
  obtain ⟨ti,fail⟩ := (hb _).mp ht
  apply fail
  intro S sub hs
  obtain ⟨G,h⟩ := hull_exists (a.closed _ ti) sub
  refine ⟨G,h.finite_of_rows hs (a.unit t ti) (a.descent t ti) ?_,h.sub,h.seeds,h.closed⟩
  intro x hx ne
  obtain ⟨j,hj,jt,p,f,q⟩ := a.factor t ti x (h.sub x hx) ne
  apply q.bound (a.closed t ti) _ h hs
  by_contra b
  exact minimal j ((hb j).mpr ⟨hj,b⟩) jt

theorem Family.generate (a : Family I E M e) (hi : i ∈ I)
    (sub : S ⊆ E ‘ i) (hs : Small S) :
    ∃ G, Hull (E ‘ i) e (M ‘ i) S G ∧ Small G := by
  obtain ⟨G,h⟩ := hull_exists (a.closed _ hi) sub
  obtain ⟨T,t,ta,st,c⟩ := a.finite hi _ sub hs
  exact ⟨G,h,t.subset (h.least _ ta st c)⟩

end Cardinals.Triples.Internal
end
