module

public import Cardinals.Triples.MatrixReject

/-!
# An arithmetic induction invariant for all rows

The invariant quantifies over raw columns and transports. Its formula
is independent of the Lean family of sorts. With a correct frame it
is equivalent to the existence of a rank test realizing the row.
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

def Up (w r v : V) :=
  (∀ j < r, level w (zget (π₁ v) j) (zget (π₂ v) j)) ∧
  leq w (zget (π₁ v) r) (zget (π₂ v) r)

instance Up_def : ℒₒᵣ-relation₃[V] Up := by
  unfold Up
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply DefinableRel₃.comp (P := level)
    · infer_instance
    · apply DefinableFunction₂.comp (F := zget)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      infer_instance
    apply DefinableFunction₂.comp (F := zget)
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply DefinableRel₃.comp (P := leq)
  · infer_instance
  · apply DefinableFunction₂.comp (F := zget)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply DefinableFunction₂.comp (F := zget)
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

def Transition (w f r v : V) :=
  (f ∈ actions w ∧ Moved w f r v) ∨ (f = code w 0 0 ∧ Up w r v)

instance Transition_def : ℒₒᵣ-relation₄[V] Transition := by
  unfold Transition
  apply Definable.or
  · apply Definable.and
    · apply DefinableRel.comp (P := (· ∈ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := actions); infer_instance
    apply DefinableRel₄.comp (P := Moved) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₃.comp (F := code) <;> infer_instance
  apply DefinableRel₃.comp (P := Up) <;> infer_instance

def Good (p i : V) :=
  ∀ S U a f, Col (world p) (dep p i) S → Col (world p) (dep p i) U →
    Ok (env p i) (zget S 0) a → test p i S a →
    Transition (world p) f (dep p i) ⟪S,U⟫ →
    test p i U (move (env p i) f ⟪zget S 0,zget U 0⟫ a)

instance Good_def : ℒₒᵣ-relation[V] Good := by
  unfold Good
  apply Definable.all
  apply Definable.all
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₃.comp (P := Col)
    · apply DefinableFunction₁.comp (F := world); infer_instance
    · apply DefinableFunction₂.comp (F := dep) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := Col)
    · apply DefinableFunction₁.comp (F := world); infer_instance
    · apply DefinableFunction₂.comp (F := dep) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := Ok)
    · apply DefinableFunction₂.comp (F := env) <;> infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := test) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Transition)
    · apply DefinableFunction₁.comp (F := world); infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := dep) <;> infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableRel₄.comp (P := test)
  · infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₄.comp (F := move)
  · apply DefinableFunction₂.comp (F := env) <;> infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  infer_instance


theorem up_iff (c : Column t r S) (d : Column t r U) :
    Up (world p) r ⟪S,U⟫ ↔ Raised t r S U := by
  simp only [Up,pi₁_pair,pi₂_pair]
  have first (j : V) (hj : j < r) :
      level (world p) (zget S j) (zget U j) ↔ t.table.tie (point t S j) (point t U j) := by
    rw [← c.val hj.le,← d.val hj.le]
    exact t.rep.tied _ _
  rw [← c.val le_rfl,← d.val le_rfl]
  exact ⟨fun h => ⟨fun j hj => (first j hj).mp (h.1 j hj),(t.rep.le _ _).mp h.2⟩,
    fun h => ⟨fun j hj => (first j hj).mpr (h.earlier j hj),(t.rep.le _ _).mpr h.last⟩⟩

theorem transport {f : Action t b} (fr : Frame L (env p i))
    (c : Column t r S) (d : Column t r U) (ha : L.valid (point t S 0) a)
    (xy : t.table.le (f.fn (point t S 0)) (point t U 0)) :
    move (env p i) (code (world p) f.length f.code) ⟪zget S 0,zget U 0⟫ a =
      L.push f (point t S 0) (point t U 0) a := by
  rw [← c.val zero_le,← d.val zero_le]
  exact fr.send f _ _ _ ha xy d.start

theorem valid_iff (fr : Frame L (env p i)) (c : Column t r S) :
    Ok (env p i) (zget S 0) a ↔ L.valid (point t S 0) a := by
  rw [← c.val zero_le]
  exact fr.valid _ _

theorem Reads.good {D : RankTest L (dep p i)} (h : Reads p i D)
    (hb : b.val = base (world p)) (fr : Frame L (env p i)) : Good p i := by
  intro S U a u cs cu ok hit tr
  have c := (col_iff t).mp cs
  have d := (col_iff t).mp cu
  have ha := (valid_iff fr c).mp ok
  have yes := (h c ha).mp hit
  rcases tr with ⟨hu,m⟩ | ⟨rfl,up⟩
  · obtain ⟨f,rfl⟩ := (action_iff (t := t) hb).mp hu
    have moved := (moved_iff f c d).mp m
    have xy := (moved 0 zero_le).1
    rw [transport fr c d ha (f := f) xy]
    exact (h d (L.push_valid f ha xy d.start)).mpr (D.image c d ha f moved yes)
  have rise := (up_iff c d).mp up
  have xy := rise.mono zero_le
  have eq := transport fr c d ha (f := .unit t b) (by simpa using xy)
  change move (env p i) (code (world p) 0 0) _ _ = L.extend _ _ _ at eq
  rw [eq]
  exact (h d (L.extend_valid ha xy d.start)).mpr (D.grow c d ha rise yes)

def Good.asTest (g : Good p i) (hb : b.val = base (world p)) (fr : Frame L (env p i)) :
    RankTest L (dep p i) where
  holds := test p i
  defined := by
    apply DefinableRel₄.comp (P := test) <;> infer_instance
  image c d ha f m hit := by
    rw [← transport fr c d ha (f := f) (m 0 zero_le).1]
    exact g _ _ _ _ ((col_iff t).mpr c) ((col_iff t).mpr d) ((valid_iff fr c).mpr ha)
      hit (.inl ⟨(action_iff (t := t) hb).mpr ⟨f,rfl⟩,(moved_iff f c d).mpr m⟩)
  grow c d ha up hit := by
    unfold Slots.extend
    rw [← transport fr c d ha (f := .unit t b) (by simpa using up.mono zero_le)]
    exact g _ _ _ _ ((col_iff t).mpr c) ((col_iff t).mpr d) ((valid_iff fr c).mpr ha)
      hit (.inr ⟨rfl,(up_iff c d).mpr up⟩)

theorem good_iff (hb : b.val = base (world p)) (fr : Frame L (env p i)) :
    Good p i ↔ ∃ D : RankTest L (dep p i), Reads p i D := by
  refine ⟨fun g => ⟨g.asTest hb fr,fun _ _ _ _ => Iff.rfl⟩,?_⟩
  rintro ⟨D,h⟩
  exact h.good hb fr

end Cardinals.Triples.Code.Internal.MatrixPA
end
