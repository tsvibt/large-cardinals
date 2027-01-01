module

public import Cardinals.Triples.TreeInteraction
public import Cardinals.Triples.TreeHom

/-!
# First moves under restriction and multiplication

A restriction replaces a first move outside its width by the endpoint.
The root action is constant above its enumeration domain, so this clipping
disappears when evaluating the first move of a product.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Classical

namespace Cardinals.Triples.Trees

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {I E s t x y z i j : V}

namespace Shape
variable [os : IsOrdinal s] (h : Shape s x)
include h

theorem first_ord : IsOrdinal (firstMove s x) := by
  have o : IsOrdinal (succ s) := IsOrdinal.succ
  exact IsOrdinal.of_mem h.first_mem

theorem first_le : firstMove s x ⊆ s := by
  have o := h.first_ord
  exact IsOrdinal.subset_iff.mpr (mem_succ_iff.mp h.first_mem)

theorem first_top : firstMove s x = s ↔ x = ∅ := by
  constructor
  · intro eq
    by_contra ne
    exact ne_of_mem (firstMove_spec (h.resolve_left ne) ne).1 eq
  rintro rfl
  exact firstMove_unit _

theorem act_mono (hi : i ∈ succ s) (hj : j ∈ succ s) (ij : i ⊆ j) :
    act s x i ⊆ act s x j := by
  by_cases hx : x = ∅
  · rwa [hx,act_unit,act_unit]
  have o : IsOrdinal (succ s) := IsOrdinal.succ
  have oi := IsOrdinal.of_mem hi
  have oj := IsOrdinal.of_mem hj
  have ai := IsOrdinal.of_mem (h.act_mem hi)
  by_cases jl : j ∈ len x
  · have aj := IsOrdinal.of_mem (h.act_mem hj)
    have c := h.resolve_left hx
    rcases IsOrdinal.subset_iff.mp ij with rfl | lt
    · exact subset_refl _
    have il := c.1.transitive _ jl _ lt
    apply IsOrdinal.subset_iff.mpr
    right
    rw [act_proper hx,act_proper hx,rootAct_at il,rootAct_at jl]
    exact ((enumGraph_spec c).order _ il _ jl).mp lt
  rw [act_proper (i := j) hx,rootAct_sat jl]
  exact IsOrdinal.subset_iff.mpr (mem_succ_iff.mp (h.act_mem hi))

theorem act_fix (hi : i ∈ firstMove s x) : act s x i = i := h.fix hi

theorem act_raise (hi : i ∈ s) (le : firstMove s x ⊆ i) : i ∈ act s x i := h.rise le hi

end Shape

/-- A cut needs no legality assumption on the output for its first move. -/
theorem Cut.first [IsOrdinal s] [ot : IsOrdinal t] (c : Cut E t x y)
    (sub : t ⊆ s) (h : Shape s x) :
    firstMove t y = if firstMove s x ∈ t then firstMove s x else t := by
  by_cases hx : x = ∅
  · subst x
    have st : s ∉ t := fun hs => mem_irrefl s (sub _ hs)
    rw [c.on_empty,firstMove_unit,firstMove_unit,ite_eq_right st]
  obtain ⟨_,subd,miss⟩ := firstMove_spec (h.resolve_left hx) hx
  rcases (c.out.resolve_left (fun a => hx a.1)).2 with ⟨full,rfl⟩ | ⟨nonfull,r,my,_⟩
  · have nt : firstMove s x ∉ t := by
      intro ht
      have mem : firstMove s x ∈ mask x ∩ t := by rwa [full]
      exact miss (mem_inter_iff.mp mem).1
    rw [firstMove_unit,ite_eq_right nt]
  have dt : firstMove s x ∈ t := by
    by_contra bad
    have od := h.first_ord
    have td : t ⊆ firstMove s x := by
      rcases IsOrdinal.mem_trichotomy t (firstMove s x) with lt | eq | gt
      · exact od.transitive _ lt
      · rw [eq]
      exact (bad gt).elim
    exact nonfull (inter_eq_right_of_subset (subset_trans td subd))
  rw [ite_eq_left dt]
  apply firstMove_eq r.ne dt
  · rw [my]
    exact fun _ u => mem_inter_iff.mpr ⟨subd _ u,ot.transitive _ dt _ u⟩
  rw [my]
  exact fun m => miss (mem_inter_iff.mp m).1

theorem Forest.shape {A : V → V → Prop} (a : Forest I E A)
    (hs : s ∈ I) (hx : x ∈ E ‘ s) : Shape s x := by
  by_cases ne : x = ∅
  · exact .inl ne
  exact .inr (a.law hs hx ne).1

theorem Forest.first_product (a : Forest I E Interaction)
    (hs : s ∈ I) (hx : x ∈ E ‘ s) (hy : y ∈ E ‘ s) (p : Product E x y z) :
    firstMove s z = act s x (firstMove s y) := by
  rcases p with ⟨rfl,rfl⟩ | ⟨ne,i,c,rfl⟩
  · rw [act_unit]
  have os := a.ord_at hs
  have l := a.len_mem hs hx ne
  have ol := IsOrdinal.of_mem l
  have sub := os.transitive _ l
  have dom : i ∈ domain (rule x) := by
    rw [(a.raw hs hx ne).2.2]
    exact a.cut_mem hs sub hy c
  have key := ((a.law hs hx ne).2.1 i dom).2.1
  rw [key,c.first sub (a.shape hs hy),act_proper ne]
  by_cases h : firstMove s y ∈ len x
  · rw [ite_eq_left h]
  rw [ite_eq_right h,rootAct_sat (mem_irrefl _),rootAct_sat h]

end Cardinals.Triples.Trees
end
