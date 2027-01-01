module

public import Cardinals.Triples.TuplePull
public import Cardinals.Triples.LabelLow

/-!
# Reading a row on a triple of assignment coordinates

Use both rank-two readings of the enumerated domain. The only
filter hypotheses left here concern a positive first label. A
bottom first label has fixed answers at every admissible tuple.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
section
variable {w B H h n m r S U a u v x y z i j k D N d : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)}
open Signs

def triple (L : Slots t (point t B H)) (m i j k : V) (hi : i < m) (hj : j < m) (hk : k < m) :
    Projection (domain L m) (L.prod (L.prod L)) where
  fn a := ⟪item a i,item a j,item a k⟫
  defined := by
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := item) <;> infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := item) <;> infer_instance
    apply DefinableFunction₂.comp (F := item) <;> infer_instance
  valid x a ha := by
    rw [Slots.prod_valid,Slots.prod_valid]
    exact ⟨ha.2 _ hi,ha.2 _ hj,ha.2 _ hk⟩
  push f x y a _ _ _ := by
    rw [Slots.prod_push,Slots.prod_push,push_item _ _ _ _ _ hi,
      push_item _ _ _ _ _ hj,push_item _ _ _ _ _ hk]

def threeQualified (E : RankTest L r) (le : r ≤ h) :
    RankTest (L.prod (L.prod L)) h :=
  ((E.left (L.prod L)).raise le).both (fresh L (twoQualified E le))

theorem project_three {E : RankTest L r} {le : r ≤ h}
    {A : Signs (L.prod (L.prod L)) (1+1)} (ok : Safe (threeQualified E le) A (0+1))
    (hi : i < m) (hj : j < m) (hk : k < m) :
    Safe ((allTest E m).raise le) ((triple L m i j k hi hj hk).signs A) (0+1) := by
  apply Projection.safe _ ok
  intro S a _ held
  simp only [threeQualified,RankTest.both,RankTest.raise,RankTest.left,fresh,twoQualified,
    triple,pi₁_pair,pi₂_pair]
  exact ⟨held _ hi,held _ hj,held _ hk⟩

end

namespace Row
open Signs
variable {w h r i j k S m a : V}
variable (t : Valid false (graph w) (unit w) (carrier w)) (B H : V)
    (hb : (point t B H).val = base w) (d : LabelsPA.Filter V)

def labels := (Ground.pool t H B d).system t hb

def reads : Signs ((labels t B H hb d).prod ((labels t B H hb d).prod
    (labels t B H hb d))) (1+1) :=
  ⟨(Ground.policy t H B d).restricted.ordered.reading t hb (i := 2) (.inl rfl),
   (Ground.policy t H B d).restricted.ordered.reading t hb (i := 3) (.inr rfl)⟩

theorem bottom (ha : ((labels t B H hb d).prod ((labels t B H hb d).prod
    (labels t B H hb d))).valid (point t S 0) a) (lo : π₁ (π₁ a) = base w) :
    ¬(reads t B H hb d).pos.holds S a ∧ (reads t B H hb d).neg.holds S a := by
  have p : Ground.CodeAt t H B d (point t S 0) (LabelsPA.fieldAt (π₁ a) 5) (π₁ a) :=
    ⟨ha.1,lo,rfl⟩
  have ans := Ground.answers t H B d (u := π₁ (π₂ a)) (v := π₂ (π₂ a)) p ha.2.1
    (coord t S 1) (coord t S (1+1))
  exact ⟨fun yes => (Syntax.lt2 (V := V)).ne ((ans 2).mp yes),(ans 3).mpr rfl⟩

variable (E : RankTest (labels t B H hb d) r) (le : r ≤ h)

structure Positive : Prop where
  hit : ∀ S U a, Available t H h B S → Chain t h (0+1) S U →
    ((labels t B H hb d).prod ((labels t B H hb d).prod (labels t B H hb d))).valid
      (point t S 0) a → (threeQualified E le).holds S a → π₁ (π₁ a) ≠ base w →
    ¬((reads t B H hb d).pos.holds S a ∧ (reads t B H hb d).neg.holds S a)
  miss : ∀ S a, Available t H h B S → Column t h S →
    ((labels t B H hb d).prod ((labels t B H hb d).prod (labels t B H hb d))).valid
      (point t S 0) a → (threeQualified E le).holds S a → π₁ (π₁ a) ≠ base w →
    ¬((reads t B H hb d).pos.K.holds S a ∧ (reads t B H hb d).neg.K.holds S a)

theorem safe (high : 1+1 < h) (ok : Positive t B H hb d E le) :
    Safe (threeQualified E le) (reads t B H hb d) (0+1) := by
  constructor
  · intro S U a av path ha held pair
    by_cases lo : π₁ (π₁ a) = base w
    · exact (bottom t B H hb d ha lo).1 pair.1
    exact ok.hit S U a av path ha held lo pair
  intro S U a av path ha held pair
  by_cases lo : π₁ (π₁ a) = base w
  · exact (reads t B H hb d).neg.conflict (path.source.truncate (lt_iff_succ_le.mp high))
      ha pair.2 (bottom t B H hb d ha lo).2
  exact ok.miss S a av path.source ha held lo pair

theorem coordinates (high : 1+1 < h) (ok : Positive t B H hb d E le)
    (hi : i < m) (hj : j < m) (hk : k < m) :
    Safe ((allTest E m).raise le)
      ((triple (labels t B H hb d) m i j k hi hj hk).signs (reads t B H hb d)) (0+1) :=
  project_three (safe t B H hb d E le high ok) hi hj hk

end Row

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
