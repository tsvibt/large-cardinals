module

public import Cardinals.Triples.LabelSlots

/-!
# The two bits and rollback of input labels

The first two tags give the bits, the next two give the readings,
and the rest encode the cell and bottom number. Compare only readings,
on agreeing cells. The rollback test here applies when the action fixes
through the whole input cell. A separate test on the old lower range
is needed for an action fixing only below its left boundary.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


def Flagged (i a : V) := ⟪i,(0 : V)⟫ ∈ data a

instance flagged_def : ℒₒᵣ-relation[V] Flagged := by
  unfold Flagged
  apply DefinableRel.comp (P := (· ∈ ·))
  · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableFunction₁.comp (F := data); infer_instance

def Better (_x a c : V) :=
  π₁ a = π₁ c ∧ (∀ i, 4 ≤ π₁ i → (i ∈ data a ↔ i ∈ data c)) ∧
  ∀ i, (π₁ i = 2 ∨ π₁ i = 3) → i ∈ data a → i ∈ data c

instance better_def : ℒₒᵣ-relation₃[V] Better := by
  unfold Better
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply Definable.biconditional
    · apply DefinableRel.comp (P := (· ∈ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := data); infer_instance
    apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := data); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply Definable.or
    · apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := data); infer_instance
  apply DefinableRel.comp (P := (· ∈ ·))
  · infer_instance
  apply DefinableFunction₁.comp (F := data); infer_instance

theorem better_trans (x a c d : V) (h : Better x a c) (k : Better x c d) :
    Better x a d :=
  ⟨h.1.trans k.1,fun i hi => (h.2.1 i hi).trans (k.2.1 i hi),
    fun i hi r => k.2.2 i hi (h.2.2 i hi r)⟩

def Stable (w x a : V) :=
  ∀ f y, Live w f x y →
    level w (π₁ (jump w f x y a)) (zget f (π₁ a)) ∧
    (∀ i, i < 2 → Flagged i a → Flagged i (jump w f x y a)) ∧
    ∀ i ∈ carrier w, (¬leq w i (π₁ a)) → Fixes w f i →
      Better y (jump w f x y a) (jump w (code w 0 0) x y a)

instance stable_def : ℒₒᵣ-relation₃[V] Stable := by
  unfold Stable
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := level)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₅.comp (F := jump) <;> infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := Flagged) <;> infer_instance
    apply DefinableRel.comp (P := Flagged)
    · infer_instance
    apply DefinableFunction₅.comp (F := jump) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := Fixes) <;> infer_instance
  apply DefinableRel₃.comp (P := Better)
  · infer_instance
  · apply DefinableFunction₅.comp (F := jump) <;> infer_instance
  apply DefinableFunction₅.comp (F := jump)
  · infer_instance
  · apply DefinableFunction₃.comp (F := code) <;> infer_instance
  · infer_instance
  · infer_instance
  infer_instance

namespace Filter
variable (d : Filter V)

def checked : Filter V where
  test w S x a := Stable w x a ∧ d.test w S x a
  arith := by
    have := d.arith
    apply Definable.and
    · apply DefinableRel₃.comp (P := Stable) <;> infer_instance
    apply DefinableRel₄.comp (P := d.test) <;> infer_instance

open OnePair
variable {w a i : V} (t : Valid false (graph w) (unit w) (carrier w))
    {b x y c p : Labels (carrier w)} (hb : b.val = base w)

def labels := d.checked.system t hb

include t in
theorem stable (h : d.checked.valid w x a) : Stable w x a :=
  (d.checked.fields t h).2.1

theorem bit_push (f : Action t b) (ha : (d.labels t hb).valid x a)
    (le : t.table.le (f.fn x) y) (vy : y ≠ t.table.e) (hi : i < 2) (on : Flagged i a) :
    Flagged i ((d.labels t hb).push f x y a) :=
  (d.stable t ha _ _ (live_of hb f le vy)).2.1 _ hi on

def bit (hi : i < 2) : RankTest (d.labels t hb) 0 where
  holds _ a := Flagged i a
  defined := by apply DefinableRel.comp (P := Flagged) <;> infer_instance
  image _ u ha f send := d.bit_push t hb f ha (send 0 le_rfl).1 u.start hi
  grow _ u ha raised := d.bit_push t hb (.unit t b) ha
    (by simpa using raised.mono (le_refl (0 : V))) u.start hi

def comparison := allSlots (d.labels t hb) Better

theorem transitive : TransitiveAt (d.comparison t hb) :=
  allSlots_trans _ Better better_trans

theorem comparison_arith : ℒₒᵣ-relation₃ (d.comparison t hb).rel :=
  allSlots_arith _ Better better_def

set_option maxHeartbeats 800000 in
/-- Lift an immediate field implication to all slots by the word
transport law. This uses only the comparison of the label with its
own extension already checked in its transported slot. -/
theorem rollback (bc : t.table.lt b c) (cx : t.table.le c x)
    (ha : (d.labels t hb).valid x a) (top : π₁ a = p.val) (pc : t.table.lt p c) :
    Rollback (d.comparison t hb) c x a := by
  apply allSlots_rollback _ Better bc ha
  intro j z live f fix reach vz
  have hu := (d.labels t hb).push_valid j ha (t.table.le_refl _) live
  have h := (d.stable t ha _ _ (live_of hb j (t.table.le_refl _) live)).1
  rw [top,eval_action j p] at h
  have small := j.map.lt pc (t.table.tie_ne_of_le
    (j.map.le (t.table.le_trans (t.table.le_of_lt pc) cx)) live)
  have low : ¬leq w (j.fn c) (π₁ ((d.labels t hb).push j x (j.fn x) a)) := by
    intro co
    have tr := (t.2.2.2 _ (j.fn c).property _
      ((d.checked.valid_iff _ _ _).mp hu).2.1 _ (j.fn p).property).2
    exact small ((t.rep.le (j.fn c) (j.fn p)).mp (tr co h.1))
  exact (d.stable t hu _ _ (live_of hb f reach vz)).2.2 _ (j.fn c).property low
    (fixes_of f fix)

end Filter

end Cardinals.Triples.Code.Internal.LabelsPA
end
