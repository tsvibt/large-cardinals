module

public import Cardinals.Triples.RowNames

/-!
# Internal Separation and Replacement on labels

Collection supplies a row hitting the graph over every member of the
input row. It may contain junk and need not itself be well-founded.
One more bounded recording removes the junk. Functionality is used
only to compare the resulting outputs with the requested ones.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

variable {X C : Type*} {F : Rows X C} {D : Names M} {A : Logic ℒₛₑₜ M}
    {R : M → M → M → Prop}

namespace Rows

def Collects (F : Rows X C) (b : X) (P : X → X → Prop) :=
  ∃ r, ∀ x, F.E x b → ∃ y, F.E y r ∧ P x y

def TotalOn (F : Rows X C) (b : X) (P : X → X → Prop) :=
  ∀ x, F.E x b → ∃ y, P x y

namespace Naming
variable (p : F.Naming D R) (h : F.Codes) (a : D.Reads A R)
    {x y z w t u : M} {b c : X}

def Cuts (p : F.Naming D R) (A : Logic ℒₛₑₜ M) :=
  ∀ t, IsSemiformula ℒₛₑₜ 1 t → ∀ (u : M) (b : X), F.WF b →
    ∀ i, F.Low i b → F.Row i (fun z => F.E z b ∧ p.one A t u z)

def Filters (p : F.Naming D R) (A : Logic ℒₛₑₜ M) :=
  ∀ t, IsSemiformula ℒₛₑₜ 2 t → ∀ (u : M) (b : X), F.WF b →
    ∀ r i, F.Low i r → F.Row i (fun z => F.E z r ∧ ∃ v, F.E v b ∧ p.two A t u v z)

def Collection (p : F.Naming D R) (A : Logic ℒₛₑₜ M) :=
  ∀ t, IsSemiformula ℒₛₑₜ 2 t → ∀ (u : M) (b : X), F.WF b →
    F.TotalOn b (p.two A t u) → F.Collects b (p.two A t u)

include h in
theorem total (hb : F.WF b) (funct : D.Functional A R t u) :
    F.TotalOn b (p.two A t u) := by
  intro v ev
  obtain ⟨x,hx,rfl⟩ := p.cover v (h.wf_down hb ev)
  obtain ⟨y,hy,txy,_⟩ := funct x hx
  exact ⟨_,x,y,hx,hy,rfl,rfl,txy⟩

include h a

theorem separation (cuts : p.Cuts A) (ht : IsSemiformula ℒₛₑₜ 1 t) (u : M) :
    D.Separates A R t u := by
  intro x hx
  obtain ⟨i,low,_⟩ := F.upper (F.cell (p.label x)) (F.cell (p.label x))
  obtain ⟨r,_,spec⟩ := cuts t ht u _ (p.valid x hx) i low
  have good : F.WF r := wf_of_members fun y e => h.wf_down (p.valid x hx) ((spec y).mp e).2.1
  obtain ⟨y,hy,rfl⟩ := p.cover r good
  refine ⟨y,hy,?_⟩
  intro z hz
  rw [p.member hz hy,p.member hz hx]
  constructor
  · rintro ⟨w,e,g⟩
    obtain ⟨_,f,s⟩ := (spec w).mp e
    exact ⟨⟨w,f,g⟩,(p.one_iff h a ht hz g).mp s⟩
  rintro ⟨⟨w,e,g⟩,s⟩
  exact ⟨w,(spec w).mpr ⟨F.down e low,e,(p.one_iff h a ht hz g).mpr s⟩,g⟩

/-- A competing output on another representative of the same input
must give the same set, even for an internally nonstandard matrix. -/
theorem unique (ht : IsSemiformula ℒₛₑₜ 2 t) (funct : D.Functional A R t u)
    (hx : D.name x) (hy : D.name y) (e : F.Same (p.label x) b)
    (s : A.sat ?[?[x,y],u] t) (q : p.two A t u b c) : F.Same (p.label y) c := by
  obtain ⟨v,w,hv,hw,rfl,rfl,g⟩ := q
  obtain ⟨k,hk,_,only⟩ := funct x hx
  have r := (p.two_iff h a ht hx hw e (h.refl _)).mp
    (show p.two A t u (p.label v) (p.label w) from ⟨v,w,hv,hw,rfl,rfl,g⟩)
  exact h.trans ((p.equal hy hk).mp (only _ hy s)) (h.symm ((p.equal hw hk).mp (only _ hw r)))

theorem replacement (filters : p.Filters A) (coll : p.Collection A)
    (ht : IsSemiformula ℒₛₑₜ 2 t) (funct : D.Functional A R t u) : D.HasRange A R t u := by
  intro x hx
  have good := p.valid x hx
  obtain ⟨r,hit⟩ := coll t ht u _ good (p.total h good funct)
  obtain ⟨i,low,_⟩ := F.upper (F.cell r) (F.cell r)
  obtain ⟨g,_,spec⟩ := filters t ht u _ good r i low
  have safe : F.WF g := by
    apply wf_of_members
    intro w ew
    obtain ⟨_,_,_,_,_,z,_,hz,_,rfl,_⟩ := (spec w).mp ew
    exact p.valid z hz
  obtain ⟨y,hy,rfl⟩ := p.cover g safe
  refine ⟨y,hy,?_⟩
  intro z hz
  rw [p.member hz hy]
  constructor
  · rintro ⟨w,ew,eq⟩
    obtain ⟨_,_,v,ev,tvw⟩ := (spec w).mp ew
    obtain ⟨j,hj,rfl⟩ := p.cover v (h.wf_down good ev)
    exact ⟨j,hj,(p.member hj hx).mpr (h.has_of_mem ev),
      (p.two_iff h a ht hj hz (h.refl _) eq).mp tvw⟩
  rintro ⟨j,hj,m,s⟩
  obtain ⟨v,ev,e⟩ := (p.member hj hx).mp m
  obtain ⟨w,ew,q⟩ := hit v ev
  exact ⟨w,(spec w).mpr ⟨F.down ew low,ew,v,ev,q⟩,p.unique h a ht funct hj hz e s q⟩

theorem schemes (cuts : p.Cuts A) (filters : p.Filters A) (coll : p.Collection A) :
    D.Schemes A R where
  separate := fun _ ht u => p.separation h a cuts ht u
  range := fun _ ht _ => p.replacement h a filters coll ht

end Naming
end Rows

end Cardinals.Triples.Selection
end
