module

public import Cardinals.Triples.TreeCardinality
public import Cardinals.Triples.TreeFamily

/-!
# The rank bounds in the upper argument

Huge.stage starts with {∅}, and at a limit already takes a power set.
Membership below μ therefore uses the union of stages indexed by μ.
We bound whole levels and their operation graphs below μ, and individual
labels at μ. The exceptional label at μ+1 is outside this argument.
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

/-- Membership in the union of stages before μ. -/
def BelowStage (μ x : V) := ∃ a ∈ μ, x ∈ Huge.stage a

instance belowStage_def : ℒₛₑₜ-relation[V] BelowStage := by unfold BelowStage; card_def

namespace BelowStage

theorem stage_short (m : Inaccessible μ) (ha : a ∈ μ) : Short μ (Huge.stage a) := by
  have om := m.1
  refine Huge.set_induction (fun b => b ∈ μ → Short μ (Huge.stage b)) (by card_def) ?_ a ha
  intro b ih hb
  obtain ⟨S,hS⟩ := replacement_exists b Huge.stage (by card_def)
  have desc (z : V) : z ∈ ⋃ˢ S ↔ ∃ i ∈ b, z ∈ Huge.stage i := by
    simp [mem_sUnion_iff,hS]
  have pre : Short μ (⋃ˢ S) := by
    apply Short.cover m hb (fun i z => z ∈ Huge.stage i) (by card_def) (fun _ => (desc _).mp)
    exact fun i hi => ⟨_,ih i hi (om.transitive _ hb _ hi),fun _ _ h => h⟩
  apply (pre.power m).sub
  intro z hz
  exact mem_power_iff.mpr (fun u hu =>
    (desc _).mpr ((Huge.mem_stage (IsOrdinal.of_mem hb) _).mp hz u hu))

theorem transitive_stage (o : IsOrdinal a) {z : V} (hx : x ∈ Huge.stage a)
    (hz : z ∈ x) : z ∈ Huge.stage a := by
  obtain ⟨b,hb,zb⟩ := (Huge.mem_stage o x).mp hx _ hz
  apply (Huge.mem_stage o z).mpr
  intro y hy
  obtain ⟨c,hc,p⟩ := (Huge.mem_stage (IsOrdinal.of_mem hb) z).mp zb _ hy
  exact ⟨c,o.transitive _ hb _ hc,p⟩

theorem closed (m : Inaccessible μ) (h : Short μ X)
    (down : ∀ y ∈ X, BelowStage μ y) : BelowStage μ X := by
  have om := m.1
  obtain ⟨b,hb,le⟩ := h
  obtain ⟨a,ha,p⟩ := bound_choices m hb le (fun x i => x ∈ Huge.stage i)
    (by card_def) down
  exact ⟨a,ha,(Huge.mem_stage (IsOrdinal.of_mem ha) _).mpr p⟩

theorem hereditarily_short (m : Inaccessible μ) (h : BelowStage μ x) :
    ∃ B, IsTransitive B ∧ x ∈ B ∧ Short μ B := by
  have om := m.1
  obtain ⟨a,ha,hx⟩ := h
  exact ⟨_,⟨fun _ hy _ hz => transitive_stage (IsOrdinal.of_mem ha) hy hz⟩,hx,stage_short m ha⟩

theorem ordinal (m : Inaccessible μ) (ha : a ∈ μ) : BelowStage μ a := by
  refine Huge.set_induction (fun b => b ∈ μ → BelowStage μ b) (by card_def) ?_ a ha
  intro b ih hb
  exact closed m (Short.ordinal hb) (fun _ hi => ih _ hi (m.1.transitive _ hb _ hi))

theorem two (m : Inaccessible μ) (hx : BelowStage μ x) (hy : BelowStage μ y) :
    BelowStage μ ({x,y} : V) := by
  apply closed m ((Short.singleton m y).add_point m x)
  intro z hz
  rcases mem_insert.mp hz with rfl|q
  · exact hx
  exact (mem_singleton_iff.mp q).symm ▸ hy

theorem pair (m : Inaccessible μ) (hx : BelowStage μ x) (hy : BelowStage μ y) :
    BelowStage μ ⟨x,y⟩ₖ := by
  have h : BelowStage μ ({x} : V) := by simpa using two m hx hx
  exact two m h (two m hx hy)

theorem graph {g : V} (m : Inaccessible μ) (hg : g ∈ Y ^ X)
    (sm : Short μ X) (args : ∀ i ∈ X, BelowStage μ i)
    (vals : ∀ i ∈ X, BelowStage μ (g ‘ i)) : BelowStage μ g := by
  have le : CardLE g X := by
    apply card_of_codes (fun p i => p = ⟨i,g ‘ i⟩ₖ) (by card_def)
    · intro p hp
      obtain ⟨i,hi,y,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hg _ hp)
      exact ⟨i,hi,by rw [Huge.value_eq hg hp]⟩
    exact fun _ _ _ _ _ p q => p.trans q.symm
  apply closed m (sm.mono le)
  intro p hp
  obtain ⟨i,hi,y,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hg _ hp)
  rw [← Huge.value_eq hg hp]
  exact pair m (args i hi) (vals i hi)

end BelowStage

namespace Forest
variable {A : V → V → Prop} (f : Forest I E A) (m : Inaccessible μ)
include f m

/-- Induct on widths for arguments and on raw codes for values. A short
family of children has ranks with one common bound below μ. -/
theorem label_below (si : s ∈ I) (hs : s ∈ μ) (hx : x ∈ E ‘ s) : BelowStage μ x := by
  let P (u : V) := u ∈ I → u ∈ μ → ∀ z ∈ E ‘ u, BelowStage μ z
  refine Huge.set_induction P (by unfold P; card_def) ?_ s si hs x hx
  intro u prev ui hu
  refine descend (fun z => z ∈ E ‘ u → BelowStage μ z) (by card_def) ?_
  intro z down hz
  by_cases ne : z = ∅
  · subst z
    exact BelowStage.ordinal m (m.1.transitive _ m.2.1 _ empty_mem_ω)
  have r := f.raw ui hz ne
  have l := f.len_mem ui hz ne
  have sub := (f.law ui hz ne).1.2.1
  have lμ := m.1.transitive _ hu _ l
  have li := f.earlier ui l
  have hmask := BelowStage.closed m ((Short.ordinal hu).sub sub)
    (fun i hi => BelowStage.ordinal m (m.1.transitive _ hu _ (sub _ hi)))
  have ruleLow := BelowStage.graph m r.graph (f.short_of_lt m li lμ) (prev _ l li lμ)
    (fun _ hi => down _ (r.below hi) (f.child_mem ui hz ne hi))
  rw [r.1]
  exact BelowStage.pair m hmask (BelowStage.pair m (BelowStage.ordinal m lμ) ruleLow)

theorem level_below (si : s ∈ I) (hs : s ∈ μ) : BelowStage μ (E ‘ s) :=
  BelowStage.closed m (f.short_of_lt m si hs) (fun _ hx => f.label_below m si hs hx)

/-- One transitive set of cardinality below μ contains all labels at
all widths below s, including the indices needed by the constructors. -/
theorem alphabet_bound (si : s ∈ I) (hs : s ∈ μ) :
    ∃ B, IsTransitive B ∧ Short μ B ∧ ∀ r ∈ s, E ‘ r ⊆ B := by
  obtain ⟨X,hX⟩ := replacement_exists s (fun r => E ‘ r) (by card_def)
  have sx : Short μ X := by
    apply Short.cover m hs (fun r y => y = E ‘ r) (by card_def) (fun _ => (hX _).mp)
    exact fun r _ => ⟨_,Short.singleton m (E ‘ r),fun _ _ h => mem_singleton_iff.mpr h⟩
  have rank : BelowStage μ X := by
    apply BelowStage.closed m sx
    intro y hy
    obtain ⟨r,hr,rfl⟩ := (hX _).mp hy
    exact f.level_below m (f.earlier si hr) (m.1.transitive _ hs _ hr)
  obtain ⟨B,tr,mem,bd⟩ := BelowStage.hereditarily_short m rank
  exact ⟨B,tr,bd,fun r hr => tr.transitive _ (tr.transitive X mem _ ((hX _).mpr ⟨r,hr,rfl⟩))⟩

/-- At μ only individual labels are asserted to have bounded rank. -/
theorem limit_label_below (hi : μ ∈ I) (hx : x ∈ E ‘ μ) : BelowStage μ x := by
  obtain ⟨s,hs,h⟩ := f.occurs_earlier m hi (f.short_levels m hi) hx
  exact f.label_below m (f.earlier hi hs) hs h

theorem operation_below {g : V} (si : s ∈ I) (hs : s ∈ μ)
    (op : Operation E (E ‘ s) g) : BelowStage μ g := by
  have sh := f.short_of_lt m si hs
  apply BelowStage.graph m op.1 (sh.prod sh m)
  · intro p hp
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod_iff.mp hp
    exact BelowStage.pair m (f.label_below m si hs hu) (f.label_below m si hs hv)
  exact fun _ hp => f.label_below m si hs (Cardinals.Triples.Positive.at_argument op.1 hp).2

theorem projection_below {t p : V} (si : s ∈ I) (hs : s ∈ μ)
    (ti : t ∈ I) (ht : t ∈ μ) (pr : Projection E s t p) : BelowStage μ p :=
  BelowStage.graph m pr.1 (f.short_of_lt m si hs) (fun _ h => f.label_below m si hs h)
    (fun _ h => f.label_below m ti ht (pr.maps h))

omit f in
theorem enum_limit (a : Forest I E Interaction) (hi : μ ∈ I) :
    ∃ e, Huge.Bij e μ (E ‘ μ) := by
  apply Huge.bij_of_cardLE _ (a.card_limit m hi)
  apply card_of_codes (fun r z => z = initial E r) (by card_def)
  · exact fun _ hr => ⟨_,a.initial_mem hi hr,rfl⟩
  intro x _ y _ z p q
  simpa only [initial_mask] using congrArg mask (p.symm.trans q)

omit f in
/-- The rank bound at the limit is sharp for the concrete forest. -/
theorem limit_not_below (a : Forest I E Interaction) (hi : μ ∈ I) :
    ¬BelowStage μ (E ‘ μ) := by
  intro h
  obtain ⟨B,tr,hB,bd⟩ := BelowStage.hereditarily_short m h
  obtain ⟨e,enum⟩ := a.enum_limit m hi
  exact (bd.sub (tr.transitive _ hB)).no_large m ⟨e,enum.1,enum.2.1⟩

end Forest

end Cardinals.Triples.Trees
end
