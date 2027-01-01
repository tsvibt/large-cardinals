module

public import Cardinals.Triples.TreeHierarchy
public import Cardinals.Triples.TreeImageLegal
public import Cardinals.Triples.UltraGraphs

/-!
# Transport of tree operations and internal graphs of images

The elementary map sends the entire recursion to a target recursion.
On any old target domain of cardinality ν, sequence closure gives an
internal graph evaluating the elementary map on each argument.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals
open Triples Triples.Trees

variable {V M : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]

namespace Elementary
variable {j : V → M} (hj : Elementary j) {E I x y z t : V}
include hj

theorem forest (a : Forest I E Interaction) : Forest (j I) (j E) Interaction := by
  simpa [Function.comp_def,a] using hj Forest.dfn ![I,E]

theorem tree_mem (h : x ∈ E ‘ t) : j x ∈ (j E) ‘ (j t) := by
  have eq : j (E ‘ t) = (j E) ‘ (j t) := by
    simpa [Function.comp_def] using hj value.dfn ![E ‘ t,E,t]
  rw [← eq]
  exact (hj.mem_iff _ _).mp h

theorem tree_cut (h : Cut E t x y) : Cut (j E) (j t) (j x) (j y) := by
  simpa [Function.comp_def,h] using hj Cut.dfn ![E,t,x,y]

theorem tree_product (h : Product E x y z) : Product (j E) (j x) (j y) (j z) := by
  simpa [Function.comp_def,h] using hj Product.dfn ![E,x,y,z]

theorem tree_act (s x i : V) : j (act s x i) = act (j s) (j x) (j i) := by
  simpa [Function.comp_def] using hj act.dfn ![act s x i,s,x,i]

theorem tree_mask (s x : V) : j (maskAt s x) = maskAt (j s) (j x) := by
  simpa [Function.comp_def] using hj maskAt.dfn ![maskAt s x,s,x]

theorem tree_first (s x : V) : j (firstMove s x) = firstMove (j s) (j x) := by
  simpa [Function.comp_def] using hj firstMove.dfn ![firstMove s x,s,x]

theorem tree_pair (x y : V) : j ⟨x,y⟩ₖ = ⟨j x,j y⟩ₖ := by
  simpa [Function.comp_def] using hj kpair.dfn ![⟨x,y⟩ₖ,x,y]

end Elementary

namespace Triples.Huge.Witness
variable {k l d U : V} (H : Witness k l d U)

/-- The embedding with its codomain restricted to the collapsed target. -/
abbrev J' := H.ultra.embed H.well

theorem elem : Elementary H.J' := H.ultra.embed_elementary H.well

theorem val_pair (x y : ↥H.Target) : (⟨x,y⟩ₖ : ↥H.Target).val = ⟨x.val,y.val⟩ₖ := by
  obtain ⟨u,rfl⟩ := (H.ultra.iso H.well).surjective x
  obtain ⟨v,rfl⟩ := (H.ultra.iso H.well).surjective y
  rw [← (H.ultra.iso_elementary H.well).tree_pair]
  exact H.ultra.collapse_kpair H.well u v

theorem val_empty : (∅ : ↥H.Target).val = ∅ := by
  ext x
  constructor
  · intro m
    exact (not_mem_empty (show (⟨x,H.ultra.transitive H.well (∅ : ↥H.Target).property m⟩ :
      ↥H.Target) ∈ (∅ : ↥H.Target) from m)).elim
  exact fun m => (not_mem_empty m).elim

theorem val_succ (x : ↥H.Target) : (succ x).val = succ x.val := by
  ext y
  rw [mem_succ_iff]
  constructor
  · intro m
    let z : ↥H.Target := ⟨y,H.ultra.transitive H.well (succ x).property m⟩
    exact (mem_succ_iff.mp (show z ∈ succ x from m)).imp (congrArg Subtype.val) id
  rintro (rfl | m)
  · exact mem_succ_self x
  let z : ↥H.Target := ⟨y,H.ultra.transitive H.well x.property m⟩
  exact mem_subset_refl x z m

theorem target_graph {e : V} {A : ↥H.Target} (enum : Bij e d A.val) :
    ∃ g : ↥H.Target, IsFunction g ∧ domain g = A ∧ ∀ b ∈ A, g ‘ b = H.J' b.val := by
  obtain ⟨G,inside,fn,dom,w⟩ := H.image_graph_mem enum
    (fun _ h => H.ultra.transitive H.well A.property h)
  let F : ↥H.Target := ⟨G,inside⟩
  have graph : G ∈ range G ^ A.val := dom ▸ isFunction_iff.mp fn
  have total : ∀ b ∈ A, ∃ c ∈ H.J' A.val, ⟨b,c⟩ₖ ∈ F := by
    intro b hb
    refine ⟨H.J' b.val,(H.elem.mem_iff _ _).mp hb,?_⟩
    change (⟨b,H.J' b.val⟩ₖ : ↥H.Target).val ∈ G
    rw [H.val_pair]
    change ⟨b.val,H.J b.val⟩ₖ ∈ G
    rw [← w _ hb]
    exact (Positive.at_argument graph hb).1
  obtain ⟨g,hg,r⟩ := bounded_choice A (H.J' A.val) (fun b c => ⟨b,c⟩ₖ ∈ F)
    (by definability) total
  refine ⟨g,IsFunction.of_mem hg,domain_eq_of_mem_function hg,?_⟩
  intro b hb
  have eq : (⟨b,g ‘ b⟩ₖ : ↥H.Target).val ∈ G := r b hb
  rw [H.val_pair] at eq
  exact Subtype.ext ((value_eq graph eq).symm.trans (w _ hb))

end Triples.Huge.Witness
end Cardinals
end
