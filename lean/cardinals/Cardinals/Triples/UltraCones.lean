module

public import Cardinals.Triples.UltraRecursion

/-! Coherence of the internal collapse on bounded sets of representatives.
Every predecessor of a function into a transitive set can be represented
using the same bound. Comparing any two such sets identifies equality of
collapsed values exactly with equality in the ultrapower quotient. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open FFL.FirstOrder.SetTheory.TransitiveClosure

namespace Cardinals.Triples.Huge
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I U k T S f g : V}

/-- Equality of arbitrary graph codes modulo U. -/
def Same (U f g : V) : Prop := Large U (fun i => f ‘ i = g ‘ i)

instance same_def (U : V) : ℒₛₑₜ-relation (Same U) := by
  unfold Same Large
  definability

theorem Graph.bound (f : Graph I) : ∃ T : V, IsTransitive T ∧ f.code ∈ T ^ I := by
  obtain ⟨Y,hy⟩ := f.total
  refine ⟨transClosure Y,isTransitive_transClosure,mem_function.intro ?_ ?_⟩
  · intro p hp
    obtain ⟨x,hx,y,hxy,rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp hy).1 p hp)
    exact kpair_mem_iff.mpr ⟨hx,self_subset_transClosure _ hxy⟩
  · exact exists_unique_of_mem_function hy

namespace Ultra

variable (h : Ultra I U)
include h

def point (hf : f ∈ T ^ I) : h.Model := h.mk ⟨f,T,hf⟩

theorem point_eq (hf : f ∈ T ^ I) (hg : g ∈ S ^ I) :
    h.point hf = h.point hg ↔ Same U f g := h.mk_eq _ _

theorem point_mem (hf : f ∈ T ^ I) (hg : g ∈ S ^ I) :
    h.point hf ∈ h.point hg ↔ Below U f g := Iff.rfl

theorem closed (trans : IsTransitive T) (hg : g ∈ T ^ I)
    (x : h.Model) (hx : x ∈ h.point hg) :
    ∃ f : V, ∃ hf : f ∈ T ^ I, h.point hf = x := by
  obtain ⟨f,rfl⟩ := h.surj x
  obtain ⟨D,hD,p⟩ := (h.mk_mem f ⟨g,T,hg⟩).mp hx
  let R (i z : V) := f.read i ∈ T → z = f.read i
  have total (i : V) (hi : i ∈ I) : ∃ z ∈ T, R i z := by
    by_cases a : f.read i ∈ T
    · exact ⟨_,a,fun _ => rfl⟩
    · exact ⟨_,range_subset_of_mem_function hg _ (value_mem_range hg hi),fun b => (a b).elim⟩
  obtain ⟨r,hr,eq⟩ := bounded_choice I T R (by unfold R; definability) total
  refine ⟨r,hr,(h.mk_eq _ _).mpr ⟨D,hD,?_⟩⟩
  intro i hi
  have hI := (h.2.1 D hD).1 i hi
  exact eq i hI (trans.transitive _ (range_subset_of_mem_function hg _
    (value_mem_range hg hI)) _ (p i hi))

end Ultra

namespace Collapse

/-- A simultaneous collapse assignment on all codes in a given bound. -/
def Assign (I U T c : V) : Prop :=
  ∀ x ∈ T ^ I, ∀ y, y ∈ c ‘ x ↔ ∃ z ∈ T ^ I, Below U z x ∧ c ‘ z = y

variable {c d : V} (h : Ultra I U)
    (wf : IsWellFoundedRel (fun _ => True) (Below U))
include h wf

theorem compare (t : IsTransitive T) (s : IsTransitive S)
    (a : Assign I U T c) (b : Assign I U S d) :
    ∀ x ∈ T ^ I, ∀ y ∈ S ^ I, c ‘ x = d ‘ y ↔ Same U x y := by
  let P (x : V) := ∀ y ∈ S ^ I, c ‘ x = d ‘ y ↔ Same U x y
  refine induction_on wf (T ^ I) P (by unfold P; definability) ?_
  intro x hx ih y hy
  have prev (v : V) (hv : v ∈ T ^ I) (vx : Below U v x) (w : V) (hw : w ∈ S ^ I) :
      c ‘ v = d ‘ w ↔ h.point hv = h.point hw :=
    (ih v hv vx w hw).trans (h.point_eq hv hw).symm
  rw [← h.point_eq hx hy]
  constructor
  · intro eq
    apply mem_ext_iff.mpr
    intro u
    constructor
    · intro ux
      obtain ⟨v,hv,rfl⟩ := h.closed t hx u ux
      have vc := (a _ hx _).mpr ⟨v,hv,ux,rfl⟩
      rw [eq] at vc
      obtain ⟨w,hw,wy,ev⟩ := (b _ hy _).mp vc
      rw [(prev _ hv ux _ hw).mp ev.symm]
      exact wy
    · intro uy
      obtain ⟨w,hw,rfl⟩ := h.closed s hy u uy
      have wd := (b _ hy _).mpr ⟨w,hw,uy,rfl⟩
      rw [← eq] at wd
      obtain ⟨v,hv,vx,ew⟩ := (a _ hx _).mp wd
      rw [← (prev _ hv vx _ hw).mp ew]
      exact vx
  · intro eq
    apply mem_ext_iff.mpr
    intro u
    rw [a _ hx,b _ hy]
    constructor
    · rintro ⟨v,hv,vx,rfl⟩
      have vy : h.point hv ∈ h.point hy := eq ▸ (show h.point hv ∈ h.point hx from vx)
      obtain ⟨w,hw,ew⟩ := h.closed s hy _ vy
      exact ⟨w,hw,(h.point_mem _ _).mp (ew.symm ▸ vy),(prev _ hv vx _ hw).mpr ew.symm |>.symm⟩
    · rintro ⟨w,hw,wy,rfl⟩
      have wx : h.point hw ∈ h.point hx := eq.symm ▸ (show h.point hw ∈ h.point hy from wy)
      obtain ⟨v,hv,ev⟩ := h.closed t hx _ wx
      have vx : Below U v x := (h.point_mem hv hx).mp (ev.symm ▸ wx)
      exact ⟨v,hv,vx,(prev _ hv vx _ hw).mpr ev⟩


omit h in
theorem assign (I T : V) :
    ∃ c : V, Assign I U T c ∧ ∀ f ∈ T ^ I, Val U (T ^ I) f (c ‘ f) := by
  obtain ⟨_,c,_,hc⟩ := graph wf (T ^ I)
  refine ⟨c,?_,hc⟩
  intro x hx y
  rw [spec wf (hc x hx)]
  constructor
  · rintro ⟨z,hz,b,v⟩
    exact ⟨z,hz,b,unique wf (hc _ hz) v⟩
  · rintro ⟨z,hz,b,rfl⟩
    exact ⟨z,hz,b,hc _ hz⟩

/-- Graph of the class collapse. A witness is a partial collapse assignment
on a transitive bound, all coded by sets of V. -/
def Maps (I U f y : V) : Prop :=
  ∃ T : V, IsTransitive T ∧ f ∈ T ^ I ∧ Val U (T ^ I) f y

def mapsDef : SetTheorySemisentence 4 :=
  f“I U f y. ∃ T, !IsTransitive.dfn T ∧ f ∈ !function.dfn T I ∧
    !valDef U (!function.dfn T I) f y”

instance maps_defined : ℒₛₑₜ-relation₄[V] Maps via mapsDef :=
  ⟨fun _ => by simp [Maps,mapsDef]⟩

instance maps_def (I U : V) : ℒₛₑₜ-relation (Maps I U) := by
  refine ⟨⟨mapsDef.emb/[&I,&U,#0,#1],?_⟩⟩
  intro v
  simp

omit h in
theorem exists_maps (f : Graph I) : ∃ y : V, Maps I U f.code y := by
  obtain ⟨T,t,hf⟩ := f.bound
  obtain ⟨y,v⟩ := total wf (T ^ I) _ hf
  exact ⟨y,T,t,hf,v⟩

variable {x y : V}

theorem maps_eq (a : Maps I U f x) (b : Maps I U g y) :
    x = y ↔ Same U f g := by
  obtain ⟨T,t,hf,v⟩ := a
  obtain ⟨S,s,hg,w⟩ := b
  obtain ⟨c,ac,hc⟩ := assign wf I T
  obtain ⟨d,ad,hd⟩ := assign wf I S
  rw [unique wf v (hc _ hf),unique wf w (hd _ hg)]
  exact compare h wf t s ac ad _ hf _ hg

theorem maps_mem (a : Maps I U f x) (b : Maps I U g y) :
    x ∈ y ↔ Below U f g := by
  obtain ⟨T,t,hf,v⟩ := a
  obtain ⟨S,s,hg,w⟩ := b
  rw [spec wf w]
  constructor
  · rintro ⟨z,hz,zy,vz⟩
    have eq := (h.point_eq hf hz).mpr
      ((maps_eq h wf ⟨T,t,hf,v⟩ ⟨S,s,hz,vz⟩).mp rfl)
    exact (h.point_mem hf hg).mp (eq.symm ▸ (show h.point hz ∈ h.point hg from zy))
  · intro b
    obtain ⟨z,hz,eq⟩ := h.closed s hg (h.point hf) b
    obtain ⟨u,vu⟩ := total wf (S ^ I) z hz
    have ux := (maps_eq h wf ⟨S,s,hz,vu⟩ ⟨T,t,hf,v⟩).mpr ((h.point_eq _ _).mp eq)
    exact ⟨z,hz,(h.point_mem hz hg).mp (eq.symm ▸ (show h.point hf ∈ h.point hg from b)), ux ▸ vu⟩

omit h in
theorem maps_down (a : Maps I U f x) (hy : y ∈ x) :
    ∃ g : Graph I, Maps I U g.code y := by
  obtain ⟨T,t,hf,v⟩ := a
  obtain ⟨g,hg,_,vg⟩ := (spec wf v y).mp hy
  exact ⟨⟨g,T,hg⟩,T,t,hg,vg⟩

end Collapse
end Cardinals.Triples.Huge
end
