module

public import Cardinals.Triples.TreeCardBasic

/-!
# An internal union of μ many short sets has size at most μ

Pick the next unused element from the least possible layer. If an
element were missed, the μ choices would inject into the union through
its layer. That union is short. This avoids any external enumeration of
the model, and does not need a separate theorem on infinite products.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
open Iteration
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {μ X Y Z D S I E T x y a b s : V}

local macro "card_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

open Cardinals.Triples.Positive (cardLE_of_covered limit_of_inaccessible)

theorem Short.no_large (h : Short μ X) (m : Inaccessible μ) : ¬CardLE μ X := by
  intro le
  obtain ⟨b,hb,small⟩ := h
  obtain ⟨f,hf,inj⟩ := le.trans small
  obtain ⟨x,hx,y,hy,ne,eq⟩ := Huge.repeat_row m hb (fun x i => f ‘ x = i) (by card_def)
  exact ne (Huge.inj_eval hf inj hx hy
    ((eq _ (Cardinals.Triples.Positive.at_argument hf hx).2).mp rfl).symm)

/-- In any nonempty subset, some element lies in the earliest layer
meeting it. Never choose from an empty set in this argument. -/
private theorem first_layer (m : Inaccessible μ) (R : V → V → Prop) (dR : ℒₛₑₜ-relation R)
    (cov : ∀ x ∈ X, ∃ i ∈ μ, R i x) :
    ∃ g, ∀ B, B ⊆ X → IsNonempty B → g ‘ B ∈ B ∧
      ∃ i ∈ μ, R i (g ‘ B) ∧ ∀ j ∈ i, ∀ x ∈ B, ¬R j x := by
  let P (B y : V) := y ∈ B ∧ ∃ i ∈ μ, R i y ∧ ∀ j ∈ i, ∀ x ∈ B, ¬R j x
  obtain ⟨_,g,_,pick⟩ := Huge.internal_choice (℘ X) P (by unfold P; card_def)
  refine ⟨g,?_⟩
  intro B sub ne
  apply pick _ (mem_power_iff.mpr sub)
  obtain ⟨S,hS⟩ := separation_exists μ (fun i => ∃ x ∈ B, R i x) (by card_def)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨i,hi,hit⟩ := cov _ (sub _ hx)
  have non : IsNonempty S := ⟨_,(hS _).mpr ⟨hi,x,hx,hit⟩⟩
  obtain ⟨j,hj,least⟩ := foundation S
  obtain ⟨jm,y,hy,r⟩ := (hS _).mp hj
  exact ⟨y,hy,j,jm,r,fun a aj z hz q =>
    least _ ((hS _).mpr ⟨m.1.transitive _ jm _ aj,z,hz,q⟩) aj⟩

theorem card_of_short_layers (m : Inaccessible μ) (R : V → V → Prop)
    (dR : ℒₛₑₜ-relation R) (cov : ∀ x ∈ X, ∃ i ∈ μ, R i x)
    (each : ∀ i ∈ μ, ∃ Y, Short μ Y ∧ ∀ x ∈ X, R i x → x ∈ Y) :
    CardLE X μ := by
  have om := m.1
  obtain ⟨g,first⟩ := first_layer m R dR cov
  let next (p : V) := g ‘ (X \ range p)
  obtain ⟨f,att,len⟩ := Replacement.attempt_function_exists next
    (by unfold next; card_def) (IsOrdinal.toOrdinal μ)
  change lh f = μ at len
  have fn := att.1.IsFunction
  have dom : domain f = μ := att.1.domain_eq.trans len
  apply cardLE_of_covered (f := f)
  intro x hx
  by_contra miss
  obtain ⟨a,ha,ra⟩ := cov x hx
  obtain ⟨b,hb,ab⟩ := limit_of_inaccessible m a ha
  have ob := IsOrdinal.of_mem hb
  obtain ⟨Y,hY⟩ := separation_exists X (fun y => ∃ i ∈ b, R i y) (by card_def)
  have small : Short μ Y := by
    apply Short.cover m hb R dR (fun _ hy => ((hY _).mp hy).2)
    intro i hi
    obtain ⟨Z,s,sub⟩ := each i (om.transitive _ hb _ hi)
    exact ⟨Z,s,fun y hy => sub y ((hY _).mp hy).1⟩
  have hit {i y : V} (p : ⟨i,y⟩ₖ ∈ f) : i ∈ μ ∧ y ∈ Y ∧ y ∉ range (f ↾ i) := by
    have hi : i ∈ μ := dom ▸ mem_domain_of_kpair_mem p
    let B := X \ range (f ↾ i)
    have keep : x ∈ B := by
      apply mem_sdiff_iff.mpr
      refine ⟨hx,?_⟩
      intro already
      obtain ⟨j,hj⟩ := mem_range_iff.mp already
      obtain ⟨q,ji⟩ := kpair_mem_restrict_iff.mp hj
      exact miss ⟨j,om.transitive _ hi _ ji,q⟩
    have eq : y = g ‘ B := (att.2 i (len.symm ▸ hi) y).mp p
    obtain ⟨inB,j,hj,r,least⟩ := first B (fun _ z => (mem_sdiff_iff.mp z).1) ⟨_,keep⟩
    obtain ⟨yx,fresh⟩ := mem_sdiff_iff.mp inB
    have jb : j ∈ b := by
      rcases om.trichotomy j hj a ha with lt|rfl|gt
      · exact ob.transitive _ ab _ lt
      · exact ab
      exact (least a gt x keep ra).elim
    rw [eq]
    exact ⟨hi,(hY _).mpr ⟨yx,j,jb,r⟩,fresh⟩
  apply small.no_large m
  refine ⟨f,?_,?_⟩
  · have sub : range f ⊆ Y := by
      intro y hy
      obtain ⟨i,p⟩ := mem_range_iff.mp hy
      exact (hit p).2.1
    rw [← dom]
    exact mem_function_of_mem_function_of_subset (IsFunction.mem_function f) sub
  intro i j z p q
  obtain ⟨hi,_,fresh⟩ := hit p
  obtain ⟨hj,_,fresh'⟩ := hit q
  rcases om.trichotomy i hi j hj with ij|eq|ji
  · exact (fresh' (mem_range_iff.mpr ⟨i,kpair_mem_restrict_iff.mpr ⟨p,ij⟩⟩)).elim
  · exact eq
  exact (fresh (mem_range_iff.mpr ⟨j,kpair_mem_restrict_iff.mpr ⟨q,ji⟩⟩)).elim

end Cardinals.Triples.Trees
end
