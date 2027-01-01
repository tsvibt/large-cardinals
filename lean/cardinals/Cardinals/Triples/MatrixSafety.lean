module

public import Cardinals.Triples.MatrixSigns
public import Cardinals.Triples.MatrixInduction

/-!
# Reading the sign exclusions directly from a numeric directory

No definability is required of the Lean family of entries, signs or
slot types. Each directory record stores the cost and five indices
into the same computed matrix. Agreement on legitimate queries suffices.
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

open Signs
variable {p d j n B H h : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {u : Entry t B H h}

def fieldAt (d j k : V) := zget (zget d j) k

instance fieldAt_def : ℒₒᵣ-function₃[V] fieldAt := by
  unfold fieldAt
  apply DefinableFunction₂.comp (F := zget)
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  infer_instance

structure Packet (p d j : V)
    {w : V} {t : Valid false (graph w) (unit w) (carrier w)}
    {B H h : V} (u : Entry t B H h) : Prop where
  cost : fieldAt d j 0 = u.cost
  rank : u.rank < h
  context : Stored p (fieldAt d j 1) u.context
  pos : Stored p (fieldAt d j 2) u.answer.pos
  neg : Stored p (fieldAt d j 3) u.answer.neg
  kpos : Stored p (fieldAt d j 4) u.answer.pos.K
  kneg : Stored p (fieldAt d j 5) u.answer.neg.K

def Clear (t : Valid false (graph (world p)) (unit (world p)) (carrier (world p)))
    (B H h d j : V) : Prop :=
  ∀ S W a, Available t H h B S → Chain t h (fieldAt d j 0) S W →
    Ok (env p (fieldAt d j 1)) (zget S 0) a → test p (fieldAt d j 1) S a →
    (¬(test p (fieldAt d j 2) S a ∧ test p (fieldAt d j 3) S a)) ∧
    (¬(test p (fieldAt d j 4) S a ∧ test p (fieldAt d j 5) S a))

theorem clear_def (t : Valid false (graph (world p)) (unit (world p)) (carrier (world p)))
    (B H h d : V) : ℒₒᵣ-predicate (Clear t B H h d) := by
  unfold Clear
  apply Definable.all
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Available t) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Chain t)
    · infer_instance
    · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
    all_goals infer_instance
  apply Definable.imp
  · apply DefinableRel₃.comp (P := Ok)
    · apply DefinableFunction₂.comp (F := env)
      · infer_instance
      apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := test)
    · infer_instance
    · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
    · infer_instance
    infer_instance
  apply Definable.and
  · apply Definable.not
    apply Definable.and
    · apply DefinableRel₄.comp (P := test)
      · infer_instance
      · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
      · infer_instance
      infer_instance
    apply DefinableRel₄.comp (P := test)
    · infer_instance
    · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
    · infer_instance
    infer_instance
  apply Definable.not
  apply Definable.and
  · apply DefinableRel₄.comp (P := test)
    · infer_instance
    · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
    · infer_instance
    infer_instance
  apply DefinableRel₄.comp (P := test)
  · infer_instance
  · apply DefinableFunction₃.comp (F := fieldAt) <;> infer_instance
  · infer_instance
  infer_instance

theorem Packet.iff_clear (z : Packet p d j u) : Clear t B H h d j ↔ u.correct := by
  unfold Clear
  rw [z.cost]
  constructor
  · intro cl
    constructor
    · intro S W a av path ha ctx hit
      have c := path.source
      have a0 := c.truncate z.rank.le
      exact (cl S W a av path ((valid_iff z.context.frame c).mpr ha)
        ((z.context.reads c ha).mpr ctx)).1
        ⟨(z.pos.reads a0 ha).mpr hit.1,(z.neg.reads a0 ha).mpr hit.2⟩
    intro S W a av path ha ctx hit
    have c := path.source
    have a1 := c.truncate (lt_iff_succ_le.mp z.rank)
    exact (cl S W a av path ((valid_iff z.context.frame c).mpr ha)
      ((z.context.reads c ha).mpr ctx)).2
      ⟨(z.kpos.reads a1 ha).mpr hit.1,(z.kneg.reads a1 ha).mpr hit.2⟩
  intro ok S W a av path hv hc
  have c := path.source
  have ha := (valid_iff z.context.frame c).mp hv
  have ctx := (z.context.reads c ha).mp hc
  have a0 := c.truncate z.rank.le
  have a1 := c.truncate (lt_iff_succ_le.mp z.rank)
  exact ⟨fun hit => ok.direct av path ha ctx
      ⟨(z.pos.reads a0 ha).mp hit.1,(z.neg.reads a0 ha).mp hit.2⟩,
    fun hit => ok.dual av path ha ctx
      ⟨(z.kpos.reads a1 ha).mp hit.1,(z.kneg.reads a1 ha).mp hit.2⟩⟩

theorem directory_safe (rows : V → Entry t B H h)
    (base : Column t H B) (packets : ∀ i < n, Packet p d i (rows i))
    (localRules : ∀ i < n, Instruction (fun v => ∃ k < i, rows k = v) (rows i))
    (low : j < n) : (rows j).correct := by
  have ar : ℒₒᵣ-predicate[V] (fun i => i < n → Clear t B H h d i) := by
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    exact clear_def t B H h d
  apply (packets j low).iff_clear.mp
  refine Selection.strong ar ?_ j low
  intro i ih hi
  apply (packets i hi).iff_clear.mpr
  apply (localRules i hi).check base
  rintro _ ⟨k,lt,rfl⟩
  exact (packets k (lt.trans hi)).iff_clear.mp (ih k lt (lt.trans hi))

end Cardinals.Triples.Code.Internal.MatrixPA
end
