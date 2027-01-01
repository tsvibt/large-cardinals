module

public import Cardinals.Triples.TreeLiftRoot

/-!
# Comparing the three interaction tests

For a candidate root the tests use the input labels and the already
admitted children. Action values are compared even at the endpoint.
In the intersection test, a source value in either side of the equation
is automatically a target element.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge.Witness
open Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U E : V} (H : Witness k l d U)
  {t x y i a b f : ↥H.Target}

theorem val_bounded {P : ↥H.Target → Prop} {Q : V → Prop}
    (step : ∀ i ∈ a, P i ↔ Q i.val) :
    (∀ i ∈ a, P i) ↔ ∀ u ∈ a.val, Q u := by
  constructor
  · intro all u hu
    obtain ⟨i,hi,rfl⟩ := H.val_mem.mp hu
    exact (step i hi).mp (all i hi)
  exact fun all i hi => (step i hi).mpr (all _ hi)

private theorem val_image {A B D P : ↥H.Target} {F : ↥H.Target → ↥H.Target} {G : V → V}
    (step : ∀ i, (F i).val = G i.val) :
    (∀ y, y ∈ A ∩ B ↔ ∃ i ∈ D, i ∈ P ∧ y = F i) ↔
    (∀ y, y ∈ A.val ∩ B.val ↔ ∃ i ∈ D.val, i ∈ P.val ∧ y = G i) := by
  rw [← H.val_inter]
  constructor
  · intro h u
    constructor
    · intro hu
      obtain ⟨y,hy,rfl⟩ := H.val_mem.mp hu
      obtain ⟨i,hi,p,rfl⟩ := (h y).mp hy
      exact ⟨i.val,hi,p,step i⟩
    rintro ⟨j,hj,p,rfl⟩
    obtain ⟨i,hi,rfl⟩ := H.val_mem.mp hj
    rw [← step i]
    exact (h _).mpr ⟨i,hi,p,rfl⟩
  intro h y
  constructor
  · intro hy
    obtain ⟨j,hj,p,e⟩ := (h y.val).mp hy
    obtain ⟨i,hi,rfl⟩ := H.val_mem.mp hj
    exact ⟨i,hi,p,Subtype.ext (e.trans (step i).symm)⟩
  rintro ⟨i,hi,p,rfl⟩
  exact (h _).mpr ⟨i.val,hi,p,step i⟩

theorem val_rootAct (r : Root x) (cr : MaskCross (Trees.mask x) (len x) t)
    (i : ↥H.Target) : (rootAct t x i).val = rootAct t.val x.val i.val := by
  have ne := (H.val_root r).1.ne
  rw [← act_proper r.ne,← act_proper ne]
  exact H.val_action (fun _ => r) (.inr cr) i

private theorem val_equal (p q : ↥H.Target) : p = q ↔ p.val = q.val :=
  ⟨congrArg Subtype.val,Subtype.ext⟩

theorem val_interaction (f : Forest (succ (succ d)) E Interaction)
    (ht : t ∈ succ H.oldWidth) (r : Raw (H.J' E) x) (lt : len x ∈ t)
    (cr : MaskCross (Trees.mask x) (len x) t)
    (children : ∀ b ∈ (H.J' E) ‘ (len x), child x b ∈ (H.J' E) ‘ t) :
    Interaction t x ↔ Interaction t.val x.val := by
  have j := H.target_forest f
  have ts := (H.old_width_at ht).2
  have ot := j.ord_at ts
  have ol := cr.1
  have ls := j.earlier ts lt
  obtain ⟨_,m,n,_,dom⟩ := H.val_root r.root
  unfold Interaction
  rw [dom,n,m,← H.val_succ]
  apply H.val_bounded
  intro b hb
  rw [H.val_child r.root hb]
  have arg : b ∈ (H.J' E) ‘ (len x) := by rwa [← r.2.2]
  have sc := j.shape ts (children b arg)
  have sb := j.shape ls arg
  have rc (ne : child x b ≠ ∅) := (j.raw ts (children b arg) ne).root
  have rb (ne : b ≠ ∅) := (j.raw ls arg ne).root
  refine and_congr ?_ (and_congr ?_ ?_)
  · apply H.val_bounded
    intro i _
    rw [H.val_equal,H.val_action rc sc,H.val_rootAct r.root cr,
      H.val_rootAct r.root cr,H.val_action rb sb]
  · rw [H.val_equal,H.val_first rc sc,H.val_rootAct r.root cr,H.val_first rb sb]
  rw [← H.val_mask (t := t) rc,← H.val_mask (t := len x) rb]
  exact H.val_image (F := rootAct t x) (G := rootAct t.val x.val) (H.val_rootAct r.root cr)

/-- The identity and initial-cut clauses compare the labels themselves. -/
theorem val_canonical (f : Forest (succ (succ d)) E Interaction)
    (ht : t ∈ succ H.oldWidth) (r : Raw (H.J' E) x) (lt : len x ∈ t) :
    (child x ∅ = ∅ ∧
      (Trees.mask x = len x → ∀ b ∈ domain (rule x), child x b = b)) ↔
    (child x.val ∅ = ∅ ∧
      (Trees.mask x.val = len x.val → ∀ b ∈ domain (rule x.val), child x.val b = b)) := by
  have j := H.target_forest f
  have h₀ : ∅ ∈ domain (rule x) := by
    rw [r.2.2]
    exact j.empty (j.earlier (H.old_width_at ht).2 lt)
  obtain ⟨_,m,n,_,dom⟩ := H.val_root r.root
  rw [m,n,dom,← H.val_empty, H.val_child r.root h₀]
  refine and_congr (H.val_equal _ _) (imp_congr (H.val_equal _ _) ?_)
  apply H.val_bounded
  intro b hb
  rw [H.val_child r.root hb,H.val_equal]

end Cardinals.Triples.Huge.Witness
end
