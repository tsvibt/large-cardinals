module

public import Cardinals.Triples.LabelSlots

/-!
# Bounded addresses for trial columns

Strip arbitrary tails from a raw column, retaining literal carrier
values at every occupied position. No representative of a tied level
is selected. The bound works for every trial and every rank.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 1200000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable {w r i j S U p : V} {t : Valid false (graph w) (unit w) (carrier w)}

def part (w r S p : V) :=
  π₁ p ≤ r ∧ π₂ p ∈ carrier w ∧ π₂ p = zget S (π₁ p)

instance part_def : ℒₒᵣ-relation₄[V] part := by
  unfold part
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·))
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₂.comp (F := zget)
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₁); infer_instance

def clip (w r S : V) : V :=
  Classical.epsilon (fun C : V => ∀ p, p ∈ C ↔ part w r S p)

theorem mem_clip : p ∈ clip w r S ↔ part w r S p := by
  have ar : ℒₒᵣ-predicate (part w r S) := by
    apply DefinableRel₄.comp (P := part) <;> infer_instance
  obtain ⟨C,h⟩ := finite_part ar (⟪r,carrier w⟫ + 1)
  have ex : ∃ D : V, ∀ j, j ∈ D ↔ part w r S j := by
    refine ⟨C,fun j => (h j).trans ⟨And.right,fun g => ⟨?_,g⟩⟩⟩
    have bound := pair_le_pair g.1 (lt_of_mem g.2.1).le
    rw [pair_unpair] at bound
    exact lt_succ_iff_le.mpr bound
  exact Classical.epsilon_spec ex p

instance clip_def : ℒₒᵣ-function₃[V] clip := by
  have ar : ℒₒᵣ-relation₄[V] (fun a w r S => ∀ j, j ∈ a ↔ part w r S j) := by
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply DefinableRel₄.comp (P := part) <;> infer_instance
  refine ar.of_iff fun v => ?_
  change v 0 = clip (v 1) (v 2) (v 3) ↔ _
  constructor
  · rintro eq j
    rw [eq,mem_clip]
  intro h
  exact mem_ext fun j => (h j).trans mem_clip.symm

theorem clip_bound (w r S : V) : clip w r S ≤ under (⟪r,carrier w⟫ + 1) := by
  apply below_bound
  intro j hj
  have g := mem_clip.mp hj
  have bound := pair_le_pair g.1 (lt_of_mem g.2.1).le
  rwa [pair_unpair] at bound

theorem clip_pair : ⟪i,j⟫ ∈ clip w r S ↔ i ≤ r ∧ j ∈ carrier w ∧ j = zget S i := by
  rw [mem_clip]
  simp only [part,pi₁_pair,pi₂_pair]

theorem clip_map (w r S : V) : IsMapping (clip w r S) := by
  intro x hx
  obtain ⟨a,ha⟩ := mem_domain_iff.mp hx
  exact ⟨a,ha,fun _ hb => (clip_pair.mp hb).2.2.trans (clip_pair.mp ha).2.2.symm⟩

theorem get_clip (c : Column t r S) (hi : i ≤ r) :
    zget (clip w r S) i = zget S i :=
  (clip_map w r S).zget_eq_of_mem (clip_pair.mpr ⟨hi,c.mem hi,rfl⟩)

theorem point_clip (c : Column t r S) (hi : i ≤ r) :
    point t (clip w r S) i = point t S i := by
  have ok : zget (clip w r S) i ∈ carrier w := by rw [get_clip c hi]; exact c.mem hi
  exact Subtype.ext ((point_val t ok).trans ((get_clip c hi).trans (c.val hi).symm))

theorem clip_column (c : Column t r S) : Column t r (clip w r S) := by
  constructor
  · intro x y xy yr
    rw [point_clip c (xy.le.trans yr),point_clip c yr]
    exact c.strict xy yr
  rw [point_clip c le_rfl]
  exact c.visible

theorem clip_twice (c : Column t r S) : clip w r (clip w r S) = clip w r S := by
  apply mem_ext
  intro p
  rw [mem_clip,mem_clip]
  unfold part
  exact and_congr_right fun h => by rw [get_clip c h]

/-- A check on raw codes, uniform even as the trial changes. -/
def Col (w r S : V) :=
  (∀ i ≤ r, zget S i ∈ carrier w) ∧
  (∀ i j : V, i < j → j ≤ r → ¬leq w (zget S j) (zget S i)) ∧
  (¬zget S r = unit w)

instance col_def : ℒₒᵣ-relation₃[V] Col := by
  unfold Col
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.and
  · apply Definable.all
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply Definable.not
    apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply Definable.not
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply DefinableFunction₁.comp (F := unit); infer_instance

theorem col_iff (t : Valid false (graph w) (unit w) (carrier w)) :
    Col w r S ↔ Column t r S := by
  constructor
  · rintro ⟨mem,lt,ne⟩
    constructor
    · intro x y xy yr le
      have h := (t.rep.le _ _).mpr le
      rw [point_val t (mem y yr),point_val t (mem x (xy.le.trans yr))] at h
      exact lt x y xy yr h
    intro eq
    exact ne ((point_val t (mem r le_rfl)).symm.trans (congrArg Subtype.val eq))
  intro c
  refine ⟨fun _ h => c.mem h,?_,fun e => c.visible (Subtype.ext ((c.val le_rfl).trans e))⟩
  intro x y xy yr le
  apply c.strict xy yr
  apply (t.rep.le _ _).mp
  rw [c.val yr,c.val (xy.le.trans yr)]
  exact le

def Clean (w r S : V) := Col w r S ∧ clip w r S = S

instance clean_def : ℒₒᵣ-relation₃[V] Clean := by
  unfold Clean
  apply Definable.and
  · apply DefinableRel₃.comp (P := Col) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₃.comp (F := clip) <;> infer_instance
  infer_instance

theorem clean_clip (c : Column t r S) : Clean w r (clip w r S) :=
  ⟨(col_iff t).mpr (clip_column c),clip_twice c⟩

theorem clean_le (c : Clean w r S) : S ≤ under (⟪r,carrier w⟫ + 1) :=
  le_trans (le_of_eq c.2.symm) (clip_bound w r S)

end Cardinals.Triples.Code.Internal.MatrixPA
end
