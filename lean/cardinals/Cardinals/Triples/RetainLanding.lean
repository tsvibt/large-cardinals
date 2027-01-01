module

public import Cardinals.Triples.HistoryPath

/-!
# Transport by an action followed by enlargement of the last coordinate
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable {w g e s h i S T U W a : V} {t : Valid false g e s} {b : Labels s}

/-- The rank endpoint may increase. All earlier positions must match. -/
structure Landing (f : Action t b) (h S U : V) : Prop where
  earlier : ∀ i < h, t.table.tie (f.fn (point t S i)) (point t U i)
  last : t.table.le (f.fn (point t S h)) (point t U h)

namespace Landing
variable {f d j : Action t b}

theorem exact_image (go : f.Sends h S U) : Landing f h S U :=
  ⟨fun i hi => go i hi.le,(go _ le_rfl).1⟩

theorem raise_only (up : Raised t h S U) : Landing (Action.unit t b) h S U := by
  constructor
  · intro i hi
    rw [Action.unit_apply]
    exact up.earlier i hi
  rw [Action.unit_apply]
  exact up.last

theorem ident : Landing (Action.unit t b) h S S :=
  raise_only ⟨fun _ _ => t.table.tie_refl _,t.table.le_refl _⟩

theorem bound (go : Landing f h S U) (hi : i ≤ h) :
    t.table.le (f.fn (point t S i)) (point t U i) := by
  rcases hi.lt_or_eq with lt | rfl
  · exact (go.earlier _ lt).1
  exact go.last

theorem then_move (one : Landing f h S T) (two : Landing d h T U)
    (eq : j.fn = d.fn ∘ f.fn) : Landing j h S U := by
  constructor
  · intro i hi
    rw [eq]
    exact t.table.tie_trans (d.map.tie (one.earlier i hi)) (two.earlier i hi)
  rw [eq]
  exact t.table.le_trans (d.map.le one.last) two.last

theorem factor (go : Landing f h S U) (src : Column t h S) (dst : Column t h U) :
    ∃ T, Column t h T ∧ f.Sends h S T ∧ Raised t h T U := by
  obtain ⟨T,mid,sent⟩ := f.image src (t.table.tie_ne_of_le go.last dst.visible)
  exact ⟨T,mid,sent,fun i hi => t.table.tie_trans (t.table.tie_symm (sent i hi.le))
    (go.earlier i hi),t.table.le_trans (sent h le_rfl).2 go.last⟩

theorem carry (go : Landing f h S U) {L : Slots t b} (P : RankTest L h)
    (src : Column t h S) (dst : Column t h U) (ha : L.valid (point t S 0) a)
    (seen : P.holds S a) : P.holds U (L.push f (point t S 0) (point t U 0) a) := by
  obtain ⟨T,mid,sent,up⟩ := go.factor src dst
  have le := (sent 0 zero_le).1
  have moved := P.image src mid ha f sent seen
  have doneAt := P.grow mid dst (L.push_valid f ha le mid.start) up moved
  rwa [L.extend_push f ha le mid.start (up.mono zero_le) dst.start] at doneAt

end Landing

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
