module

public import Cardinals.Triples.TreeForest
public import Cardinals.Triples.UltraNode

/-!
# The old forest and the restricted embedding

Induct on the width for the arguments of the child graph, and descend
inside the raw tree for its values. This uses local size estimates only.
In particular no size estimate on the family at the queried width is
needed for individual labels. The final estimate at ν+1 is needed to
collect the graph on that whole family.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees.Forest

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {k l n U I E s x : V} {A : V → V → Prop}
    (a : Forest I E A) (W : Huge.Witness k l n U)
include a W

/-- Below and including κ every individual label is fixed, given
bounds strictly below κ on all earlier families. -/
theorem label_fixed (hs : s ∈ I) (sk : s ⊆ k)
    (cover : ∀ r ∈ s, ∃ b ∈ k, ∃ e, ∀ i ∈ E ‘ r, ∃ j ∈ b, e ‘ j = i)
    (hx : x ∈ E ‘ s) : W.J x = x := by
  let P (u : V) := u ∈ I → u ⊆ s → ∀ y ∈ E ‘ u, W.J y = y
  refine Huge.set_induction P (by unfold P Huge.Witness.J; definability) ?_ s hs
    (subset_refl s) x hx
  intro u ih hu us
  have ou := a.ord_at hu
  refine descend (fun z => z ∈ E ‘ u → W.J z = z) (by unfold Huge.Witness.J; definability) ?_
  intro z sub hz
  by_cases ne : z = ∅
  · subst z
    exact W.fixed _ (W.first.1.toIsTransitive.mem_trans empty_mem_ω W.first.2.1)
  have raw := a.raw hu hz ne
  have lenU := a.len_mem hu hz ne
  have cross := (a.law hu hz ne).1
  have prev := ih _ lenU (a.earlier hu lenU) (subset_trans (ou.transitive _ lenU) us)
  obtain ⟨b,hb,e,enum⟩ := cover _ (us _ lenU)
  have eq := W.fixed_node (sk _ (us _ lenU)) cross.orderType
    (subset_trans cross.2.1 (subset_trans us sk)) hb enum raw.2.1 raw.2.2 prev
    (fun _ hi => sub _ (raw.below hi) (a.child_mem hu hz ne hi))
  rw [raw.1]
  exact eq

/-- Up to and including ν+1 all individual labels are in the
collapsed target, given ν-sized covers at earlier widths. -/
theorem label_mem (hs : s ∈ I) (sn : s ⊆ succ n)
    (cover : ∀ r ∈ s, ∃ e, ∀ i ∈ E ‘ r, ∃ j ∈ n, e ‘ j = i)
    (hx : x ∈ E ‘ s) : x ∈ W.ultra.target W.well := by
  let P (u : V) := u ∈ I → u ⊆ s → ∀ y ∈ E ‘ u, y ∈ W.ultra.target W.well
  refine Huge.set_induction P (by unfold P; definability) ?_ s hs (subset_refl s) x hx
  intro u ih hu us
  have ou := a.ord_at hu
  refine descend (fun z => z ∈ E ‘ u → z ∈ W.ultra.target W.well) (by definability) ?_
  intro z sub hz
  by_cases ne : z = ∅
  · subst z
    exact W.ordinal_mem (mem_subset_refl _ _ (W.last.1.toIsTransitive.mem_trans
      empty_mem_ω W.last.2.1))
  have raw := a.raw hu hz ne
  have lenU := a.len_mem hu hz ne
  have cross := (a.law hu hz ne).1
  have prev := ih _ lenU (a.earlier hu lenU) (subset_trans (ou.transitive _ lenU) us)
  obtain ⟨e,enum⟩ := cover _ (us _ lenU)
  rw [raw.1]
  exact W.node_mem (sn _ (us _ lenU)) cross.orderType
    (subset_trans cross.2.1 (subset_trans us sn)) enum raw.2.1 raw.2.2 prev
    (fun _ hi => sub _ (raw.below hi) (a.child_mem hu hz ne hi))

/-- The whole old level and G* at the largest source width. -/
theorem last_graph (hs : succ n ∈ I)
    (cover : ∀ r ∈ succ (succ n), ∃ e, ∀ i ∈ E ‘ r, ∃ j ∈ n, e ‘ j = i) :
    E ‘ (succ n) ∈ W.ultra.target W.well ∧
      ∃ g ∈ W.ultra.target W.well, IsFunction g ∧ domain g = E ‘ (succ n) ∧
        ∀ i ∈ E ‘ (succ n), g ‘ i = W.J i := by
  have args (x : V) (hx : x ∈ E ‘ (succ n)) := a.label_mem W hs (subset_refl _)
    (fun r hr => cover r (mem_subset_refl _ _ hr)) hx
  obtain ⟨e,enum⟩ := cover _ (mem_succ_self _)
  exact ⟨W.covered_mem (fun i => e ‘ i) (by definability) enum args,
    W.image_graph_covered enum args⟩

end Cardinals.Triples.Trees.Forest
end
