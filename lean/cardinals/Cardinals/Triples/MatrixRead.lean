module

public import Cardinals.Triples.MatrixFrame
public import Cardinals.Triples.OnePairBits

/-!
# Correctness of local instructions on admissible inputs

A row promises agreement only on columns and assignments of its
declared sort. In particular, the data part of a leaf need not say
anything about invalid tuples.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 1500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {p i j k S U r a : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {b : Labels (carrier (world p))} {L K : Slots t b}
    {A C : RankTest L r}


def Reads (p i : V) {w : V} {t : Valid false (graph w) (unit w) (carrier w)}
    {b : Labels (carrier w)} {L : Slots t b} {r : V} (A : RankTest L r) :=
  ∀ ⦃S a⦄, Column t r S → L.valid (point t S 0) a → (test p i S a ↔ A.holds S a)

structure Line (p i : V) {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {b : Labels (carrier (world p))} (L : Slots t b) (r tag : V) : Prop where
  inside : i < len p
  depth : dep p i = r
  frame : Frame L (env p i)
  opcode : op p i = tag

theorem clip_iff (A : RankTest L r) (c : Column t r S) (ha : L.valid (point t S 0) a) :
    A.holds (clip (world p) r S) a ↔ A.holds S a := by
  have ok : L.valid (point t (clip (world p) r S) 0) a := by
    rwa [point_clip c zero_le]
  constructor
  · apply A.agree (clip_column c) c ok
    intro x hx
    rw [point_clip c hx]
    exact t.table.tie_refl _
  apply A.agree c (clip_column c) ha
  intro x hx
  rw [point_clip c hx]
  exact t.table.tie_refl _

theorem Line.read {tag : V} (h : Line p i L r tag)
    (run : ∀ S a, Clean (world p) r S → Column t r S → L.valid (point t S 0) a →
      (step p (prior p i) i ⟪S,a⟫ ↔ A.holds S a)) : Reads p i A := by
  intro S a c ha
  have ok := (h.frame.valid _ _).mpr ha
  rw [c.val zero_le] at ok
  have eq := equation h.inside (show Column t (dep p i) S by rwa [h.depth]) ok
  rw [h.depth] at eq
  exact eq.trans ((run _ _ (clean_clip c) (clip_column c)
    (by rwa [point_clip c zero_le])).trans (clip_iff A c ha))

/-- Tabulate a basic test on precisely the addresses at which it is read. -/
theorem pack_leaf (A : RankTest L r) {d : V} (fr : Frame L d) :
    ∃ u : V, ∀ S a, Clean (world p) r S → Column t r S → L.valid (point t S 0) a →
      (⟪S,a⟫ ∈ u ↔ A.holds S a) := by
  have := A.defined
  have ar : ℒₒᵣ-predicate[V] (fun v => A.holds (π₁ v) (π₂ v)) := by
    apply DefinableRel.comp (P := A.holds)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  obtain ⟨u,h⟩ := finite_part ar (⟪under (⟪r,carrier (world p)⟫+1),π₁ d⟫+1)
  refine ⟨u,fun S a clean _ ha => ?_⟩
  rw [h,pi₁_pair,pi₂_pair]
  exact and_iff_right (lt_succ_iff_le.mpr (pair_le_pair (clean_le clean)
    (lt_of_mem_rng ((fr.valid _ _).mpr ha)).le))

theorem Line.leaf (h : Line p i L r 0)
    (data : ∀ S a, Clean (world p) r S → Column t r S → L.valid (point t S 0) a →
      (⟪S,a⟫ ∈ src p i ↔ A.holds S a)) : Reads p i A := by
  apply h.read
  intro S a clean c ha
  norm_num [step,h.opcode]
  exact data S a clean c ha

theorem Line.copy {s : V} (h : Line p i L s 1) (rs : r ≤ s)
    (lt : src p i < i) (first : Reads p (src p i) A) : Reads p i (A.raise rs) := by
  apply h.read
  intro S a _ c ha
  norm_num [step,h.opcode,earlier lt h.inside]
  exact first (c.truncate rs) ha

theorem Line.meet (h : Line p i L r 2)
    (lt : src p i < i) (lt' : arg p i < i)
    (first : Reads p (src p i) A) (second : Reads p (arg p i) C) :
    Reads p i (A.both C) := by
  apply h.read
  intro S a _ c ha
  norm_num [step,h.opcode,earlier lt h.inside,earlier lt' h.inside]
  exact and_congr (first c ha) (second c ha)

theorem Line.project {D : RankTest (L.prod K) r} (h : Line p i L r 4)
    (fr : Frame K (arg p i)) (lt : src p i < i) (first : Reads p (src p i) D) :
    Reads p i (OnePair.someArg D) := by
  apply h.read
  intro S a _ c ha
  norm_num [step,h.opcode,existsArg,earlier lt h.inside]
  change (∃ z, Ok (arg p i) (zget S 0) z ∧ test p (src p i) S ⟪a,z⟫) ↔
    ∃ z, K.valid (point t S 0) z ∧ D.holds S ⟪a,z⟫
  apply exists_congr
  intro z
  rw [← c.val zero_le,fr.valid]
  exact and_congr_right fun hz => first c ((L.prod_valid K _ _ _).mpr ⟨ha,hz⟩)

end Cardinals.Triples.Code.Internal.MatrixPA
end
