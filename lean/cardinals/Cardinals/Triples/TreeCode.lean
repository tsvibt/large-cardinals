module

public import Cardinals.Triples.InternalGeneration
public import Cardinals.Triples.UltraChoice
public import Foundation.FirstOrder.SetTheory.TransitiveClosure

/-!
# Raw labels for the width recursion

The identity has code ∅. A proper tree stores its mask, the order type
of the mask and an actual graph of children. A node carries no ambient
width. Foundation in the membership model supplies child induction.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]

def node (A r f : V) : V := ⟨A,⟨r,f⟩ₖ⟩ₖ
def mask (x : V) := kpair.π₁ x
def len (x : V) := kpair.π₁ (kpair.π₂ x)
def rule (x : V) := kpair.π₂ (kpair.π₂ x)
def child (x i : V) := (rule x) ‘ i

instance node_def : ℒₛₑₜ-function₃[V] node := by unfold node; definability
instance mask_def : ℒₛₑₜ-function₁[V] mask := by unfold mask; definability
instance len_def : ℒₛₑₜ-function₁[V] len := by unfold len; definability
instance rule_def : ℒₛₑₜ-function₁[V] rule := by unfold rule; definability
instance child_def : ℒₛₑₜ-function₂[V] child := by unfold child; definability

@[simp] theorem mask_node (A r f : V) : mask (node A r f) = A := by simp [mask,node]
@[simp] theorem len_node (A r f : V) : len (node A r f) = r := by simp [len,node]
@[simp] theorem rule_node (A r f : V) : rule (node A r f) = f := by simp [rule,node]
@[simp] theorem child_node (A r f i : V) : child (node A r f) i = f ‘ i := by simp [child]

@[simp] theorem node_ne (A r f : V) : node A r f ≠ ∅ := by
  intro h
  have p : ({A} : V) ∈ node A r f := by simp [node,kpair]
  rw [h] at p
  exact not_mem_empty p

open TransitiveClosure

/-- A child of a node is in the transitive closure of the raw code.
This also works for partial graphs. -/
theorem child_below {x i y : V} (hx : x = node (mask x) (len x) (rule x))
    (hy : ⟨i,y⟩ₖ ∈ rule x) : y ∈ transClosure x := by
  have tr : IsTransitive (transClosure x) := inferInstance
  have right {a b : V} (h : ⟨a,b⟩ₖ ∈ transClosure x) : b ∈ transClosure x :=
    tr.transitive _ (tr.transitive _ h _ (show ({a,b} : V) ∈ ⟨a,b⟩ₖ by simp [kpair]))
      _ (by simp)
  have pair : ⟨len x,rule x⟩ₖ ∈ transClosure x := by
    have h : ({mask x,⟨len x,rule x⟩ₖ} : V) ∈ x := by
      conv => lhs; rw [hx]
      simp [node,kpair]
    exact tr.transitive _ (self_subset_transClosure _ h) _ (by simp)
  exact right (tr.transitive _ (right pair) _ hy)

theorem closure_sub {x z : V} (hx : x ∈ transClosure z) : transClosure x ⊆ transClosure z := by
  have sub : x ⊆ transClosure z := isTransitive_transClosure.transitive _ hx
  have p := transClosure_monotonic sub
  rwa [transClosure_eq_self_iff.mpr isTransitive_transClosure] at p

def underNode (x z : V) : Prop := x ∈ transClosure z
instance underNode_defined : ℒₛₑₜ-relation[V] underNode via
    f“x z. x ∈ !transClosure.dfn z” :=
  ⟨fun _ => by simp [underNode, -mem_transClosure_iff]⟩
instance underNode_def : ℒₛₑₜ-relation[V] underNode := underNode_defined.to_definable

/-- Internal induction over strict descendants. -/
theorem descend (P : V → Prop) (dp : ℒₛₑₜ-predicate P)
    (step : ∀ x, (∀ y ∈ transClosure x, P y) → P x) : ∀ x, P x := by
  have all : ∀ x : V, ∀ y ∈ transClosure x, P y := by
    refine Huge.set_induction (fun x => ∀ y, underNode y x → P y) (by definability) ?_
    intro x ih
    obtain ⟨B,hb⟩ := separation_exists (transClosure x)
      (fun y => P y ∧ ∀ z, underNode z y → P z) (by definability)
    have eq : B = transClosure x := by
      apply eq_transClosure_of_subset_subset
      · intro y hy
        exact (hb y).mpr ⟨self_subset_transClosure _ hy,step y (ih y hy),ih y hy⟩
      · exact fun y hy => ((hb y).mp hy).1
      constructor
      intro y hy z hz
      obtain ⟨yx,_,below⟩ := (hb y).mp hy
      have zy := self_subset_transClosure _ hz
      exact (hb z).mpr ⟨closure_sub yx _ zy,below _ zy,fun t ht => below _ (closure_sub zy _ ht)⟩
    intro y hy
    exact ((hb _).mp (eq.symm ▸ hy)).2.1
  exact fun x => step x (all x)

theorem minimal (B : V) (ne : IsNonempty B) : ∃ x ∈ B, ∀ y ∈ B, y ∉ transClosure x := by
  by_contra h
  obtain ⟨b,hb⟩ := ne
  refine descend (fun x => x ∉ B) (by definability) ?_ b hb
  intro x ih hx
  exact h ⟨x,hx,fun y hy yx => ih _ yx hy⟩


variable {E x y i : V}

/-- A root with its full child domain. Legality will impose further
equations at every node and every smaller width. -/
def Raw (E x : V) := x = node (mask x) (len x) (rule x) ∧
  IsFunction (rule x) ∧ domain (rule x) = E ‘ (len x)

instance raw_def : ℒₛₑₜ-relation[V] Raw := by unfold Raw; definability

theorem Raw.ne (h : Raw E x) : x ≠ ∅ := h.1.symm ▸ node_ne _ _ _

theorem Raw.graph (h : Raw E x) : rule x ∈ range (rule x) ^ (E ‘ (len x)) := by
  rw [← h.2.2]
  exact isFunction_iff.mp h.2.1

theorem Raw.below (h : Raw E x) (hi : i ∈ E ‘ (len x)) : child x i ∈ transClosure x := by
  obtain ⟨z,_,p⟩ := exists_of_mem_function h.graph i hi
  unfold child
  rw [Huge.value_eq h.graph p]
  exact child_below h.1 p

theorem Raw.ext (a : Raw E x) (b : Raw E y) (m : mask x = mask y)
    (l : len x = len y) (h : ∀ i ∈ E ‘ (len x), child x i = child y i) : x = y := by
  have fy := b.graph
  rw [← l] at fy
  have u := mem_function_of_mem_function_of_subset a.graph (Y₂ := range (rule x) ∪ range (rule y))
    (fun z hz => mem_union_iff.mpr (.inl hz))
  have v := mem_function_of_mem_function_of_subset fy (Y₂ := range (rule x) ∪ range (rule y))
    (fun z hz => mem_union_iff.mpr (.inr hz))
  have eq : rule x = rule y := by
    apply function_ext u v
    intro i hi z _ p
    obtain ⟨w,_,q⟩ := exists_of_mem_function v i hi
    have same : z = w := (Huge.value_eq u p).symm.trans ((h i hi).trans (Huge.value_eq v q))
    rwa [same]
  exact a.1.trans (by rw [m,l,eq]; exact b.1.symm)

end Cardinals.Triples.Trees
end

