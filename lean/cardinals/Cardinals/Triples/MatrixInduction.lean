module

public import Cardinals.Triples.MatrixLaw
public import Cardinals.Triples.SelectionLogic

/-!
# Local typing implies the rank laws at every internal row

The only semantic inputs are primitive leaves and slot frames. The
other four instructions check operand addresses, sorts and ranks.
Induction takes place in PA on Good, never on a Lean derivation.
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


def Before (dom : V → Slots t b) (i j : V) (L : Slots t b) (r : V) :=
  j < i ∧ dom j = L ∧ dep p j = r

inductive Rule (dom : V → Slots t b) (i : V) : Slots t b → V → Prop where
  | leaf {L : Slots t b} {r : V} (A : RankTest L r) (op0 : op p i = 0)
      (data : ∀ S a, Clean (world p) r S → Column t r S → L.valid (point t S 0) a →
        (⟪S,a⟫ ∈ src p i ↔ A.holds S a)) : Rule dom i L r
  | copy {L : Slots t b} {r s : V} (op1 : op p i = 1)
      (prev : Before dom i (src p i) L r) (rs : r ≤ s) : Rule dom i L s
  | meet {L : Slots t b} {r : V} (op2 : op p i = 2)
      (left : Before dom i (src p i) L r) (right : Before dom i (arg p i) L r) :
      Rule dom i L r
  | reject {L : Slots t b} {r : V} (op3 : op p i = 3)
      (prev : Before dom i (src p i) L r) : Rule dom i L (r+1)
  | project {L K : Slots t b} {r : V} (op4 : op p i = 4) (fr : Frame K (arg p i))
      (prev : Before dom i (src p i) (L.prod K) r) : Rule dom i L r

structure Typed (dom : V → Slots t b) : Prop where
  base_eq : b.val = base (world p)
  frame : ∀ i < len p, Frame (dom i) (env p i)
  rule : ∀ i < len p, Rule dom i (dom i) (dep p i)

variable {dom : V → Slots t b}

theorem Before.obtainTest (prior : Before dom i j L r)
    (typed : Typed dom) (hi : i < len p) (ih : ∀ j < i, Good p j) :
    ∃ D : RankTest L r, Reads p j D := by
  obtain ⟨lt,rfl,rfl⟩ := prior
  exact (good_iff typed.base_eq (typed.frame j (lt.trans hi))).mp (ih j lt)

theorem Rule.realize (rule : Rule dom i L r) (typed : Typed dom)
    (hi : i < len p) (fr : Frame L (env p i)) (eq : dep p i = r)
    (ih : ∀ j < i, Good p j) : ∃ D : RankTest L r, Reads p i D := by
  cases rule with
  | leaf D tag data => exact ⟨D,Line.leaf ⟨hi,eq,fr,tag⟩ data⟩
  | copy tag prev le =>
    obtain ⟨D,h⟩ := prev.obtainTest typed hi ih
    exact ⟨_,Line.copy ⟨hi,eq,fr,tag⟩ le prev.1 h⟩
  | meet tag left right =>
    obtain ⟨D,h⟩ := left.obtainTest typed hi ih
    obtain ⟨E,k⟩ := right.obtainTest typed hi ih
    exact ⟨_,Line.meet ⟨hi,eq,fr,tag⟩ left.1 right.1 h k⟩
  | reject tag prev =>
    obtain ⟨D,h⟩ := prev.obtainTest typed hi ih
    exact ⟨_,Line.reject ⟨hi,eq,fr,tag⟩ typed.base_eq prev.1 h⟩
  | project tag frame prev =>
    obtain ⟨D,h⟩ := prev.obtainTest typed hi ih
    exact ⟨_,Line.project ⟨hi,eq,fr,tag⟩ frame prev.1 h⟩

theorem Typed.good (typed : Typed dom) (hi : i < len p) : Good p i := by
  have ar : ℒₒᵣ-predicate[V] (fun j => j < len p → Good p j) := by
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply DefinableRel.comp (P := Good) <;> infer_instance
  refine Selection.strong ar ?_ i hi
  intro j ih hj
  apply (good_iff typed.base_eq (typed.frame j hj)).mpr
  exact (typed.rule j hj).realize typed hj (typed.frame j hj) rfl
    (fun k lt => ih k lt (lt.trans hj))

def Typed.output (typed : Typed dom) (hi : i < len p) : RankTest (dom i) (dep p i) :=
  (typed.good hi).asTest typed.base_eq (typed.frame i hi)

theorem Typed.computes (typed : Typed dom) (hi : i < len p) :
    Reads p i (typed.output hi) := fun _ _ _ _ => Iff.rfl

end Cardinals.Triples.Code.Internal.MatrixPA
end
