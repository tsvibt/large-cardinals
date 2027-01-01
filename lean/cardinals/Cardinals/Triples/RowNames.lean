module

public import Cardinals.Triples.RowExchange
public import Cardinals.Triples.RowBottom
public import Cardinals.Triples.AssignmentAxioms

/-!
# From raw name codes to the well-founded quotient

A name decodes to a label. Equality and membership only have to be
checked against coded matching and membership up to matching.
The parameter vector is fixed in all translations of a matrix.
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

structure Naming (F : Rows X C) (D : Names M) (R : M → M → M → Prop) where
  label : M → X
  valid : ∀ x, D.name x → F.WF (label x)
  cover : ∀ z, F.WF z → ∃ x, D.name x ∧ label x = z
  equal : ∀ {x y}, D.name x → D.name y → (R 0 x y ↔ F.Same (label x) (label y))
  member : ∀ {x y}, D.name x → D.name y → (R 1 x y ↔ F.Has (label x) (label y))

namespace Naming
variable (p : F.Naming D R) (h : F.Codes) (a : D.Reads A R)
    {x y z w t u : M} {b c : X}

def value (p : F.Naming D R) (h : F.Codes) (x : M) : h.World :=
  h.obj (p.label (D.read x)) (p.valid _ (D.read_name _))

theorem value_eq (hx : D.name x) : p.value h x = h.obj (p.label x) (p.valid x hx) := by
  apply h.obj_eq.mpr
  rw [D.read_eq hx]
  exact h.refl _

def presents (p : F.Naming D R) (h : F.Codes) : D.Presents R h.World where
  obj := p.value h
  onto := by
    intro v
    obtain ⟨b,hb,rfl⟩ := h.onto v
    obtain ⟨x,hx,rfl⟩ := p.cover b hb
    exact ⟨x,hx,p.value_eq h hx⟩
  equal := by
    intro x y hx hy
    rw [p.equal hx hy,p.value_eq h hx,p.value_eq h hy,h.obj_eq]
  member := by
    intro x y hx hy
    rw [p.member hx hy,p.value_eq h hx,p.value_eq h hy,h.obj_mem]

theorem same_iff (hx : D.name x) (hy : D.name y) :
    (p.presents h).Same x y ↔ F.Same (p.label x) (p.label y) := by
  rw [Names.Presents.Same,(p.presents h).view_eq hx,(p.presents h).view_eq hy,
    ← (p.presents h).equal hx hy,p.equal hx hy]

/-- The translated tests are evaluated on the literal labels by choosing
any valid name of that label. -/
def one (p : F.Naming D R) (A : Logic ℒₛₑₜ M) (t u : M) (b : X) :=
  ∃ x, D.name x ∧ p.label x = b ∧ A.sat ?[?[x],u] t

def two (p : F.Naming D R) (A : Logic ℒₛₑₜ M) (t u : M) (b c : X) :=
  ∃ x y, D.name x ∧ D.name y ∧ p.label x = b ∧ p.label y = c ∧ A.sat ?[?[x,y],u] t

include h a

theorem one_iff (ht : IsSemiformula ℒₛₑₜ 1 t) (hx : D.name x) (e : F.Same (p.label x) b) :
    p.one A t u b ↔ A.sat ?[?[x],u] t := by
  constructor
  · rintro ⟨y,hy,rfl,f⟩
    exact ((p.presents h).exchange_one a ht ((p.same_iff h hx hy).mpr e) u).mpr f
  intro f
  obtain ⟨y,hy,rfl⟩ := p.cover b (h.wf_transport (h.symm e) (p.valid x hx))
  exact ⟨y,hy,rfl,((p.presents h).exchange_one a ht ((p.same_iff h hx hy).mpr e) u).mp f⟩

theorem two_iff (ht : IsSemiformula ℒₛₑₜ 2 t) (hx : D.name x) (hy : D.name y)
    (e : F.Same (p.label x) b) (f : F.Same (p.label y) c) :
    p.two A t u b c ↔ A.sat ?[?[x,y],u] t := by
  constructor
  · rintro ⟨z,w,hz,hw,rfl,rfl,g⟩
    exact ((p.presents h).exchange_two a ht
      ((p.same_iff h hx hz).mpr e) ((p.same_iff h hy hw).mpr f) u).mpr g
  intro g
  obtain ⟨z,hz,rfl⟩ := p.cover b (h.wf_transport (h.symm e) (p.valid x hx))
  obtain ⟨w,hw,rfl⟩ := p.cover c (h.wf_transport (h.symm f) (p.valid y hy))
  exact ⟨z,w,hz,hw,rfl,rfl,((p.presents h).exchange_two a ht
    ((p.same_iff h hx hz).mpr e) ((p.same_iff h hy hw).mpr f) u).mp g⟩

end Naming
end Rows

end Cardinals.Triples.Selection
end
