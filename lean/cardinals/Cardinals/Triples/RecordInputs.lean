module

public import Cardinals.Triples.RecordCurrent

/-!
# Why the guarded pair rolls back

The pre-existing pair comparison operates on all slots. Both
tops are below the strict boundary, hence below the first point
of the saved cell.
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
namespace Records
open OnePair
variable {w B H h k x y p u v a z S U f r : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w} {d : LabelsPA.Filter V}
namespace Plan
variable (M : Plan t k B H hb d h)

abbrev inputs (t : Valid false (graph w) (unit w) (carrier w)) (k B H : V)
    (hb : (point t B H).val = base w) (d : LabelsPA.Filter V) (h : V) :=
  (Ground.policy t H B (Cell.policy t k B H hb d h)).restricted.ordered.signed

abbrev priorOrder (t : Valid false (graph w) (unit w) (carrier w)) (k B H : V)
    (hb : (point t B H).val = base w) (d : LabelsPA.Filter V) (h : V) :
    Comparison (Cell.pairs t k B H hb d h) :=
  (inputs t k B H hb d h).pairOrder t hb

def lowInputs (t : Valid false (graph w) (unit w) (carrier w)) (k B H : V)
    (hb : (point t B H).val = base w) (d : LabelsPA.Filter V) (h : V) :
    RankTest (Cell.pairs t k B H hb d h) 1 :=
  twoQualified (Ground.low t hb H B (Cell.policy t k B H hb d h)) le_rfl

def start (p : V) := point t (M.head.spine p) 0

theorem input_rollback (cert : M.Ready) (col : Column t (1+1) S)
    (ok : M.dom.valid (point t S 0) p)
    (hz : (Cell.pairs t k B H hb d h).valid (point t S 0) z)
    (guard : M.guard.holds S ⟪p,z⟫) (le : t.table.le (M.start p) (point t S 0)) :
    Rollback (priorOrder t k B H hb d h) (M.start p) (point t S 0) z ∧
      (lowInputs t k B H hb d h).holds S z := by
  obtain ⟨range,good⟩ := (cert.meaning.literal S p z col ok hz).1.mp guard
  let R := inputs t k B H hb d h
  have each (u : V) (hu : (Cell.domainAt t k B H hb d h).valid (point t S 0) u)
      (lo : ¬leq w (boundary (M.template (coord t S 0) p)) (π₁ u)) :
      Rollback (R.comparison t hb) (M.start p) (point t S 0) u := by
    have mem := (((pool t k B H hb d h).valid_iff _ _ _).mp hu).2.1
    let I : Labels (carrier w) := ⟨π₁ u,mem⟩
    have small : t.table.lt I (M.start p) := fun bad =>
      lo (before_trans t (cert.fields.address _ _ ok) (M.start p).property mem
        (M.bound_le cert.fields ok) ((t.rep.le (M.start p) I).mpr bad))
    exact R.rollback t hb (M.head.above ok) le hu rfl small
  exact ⟨R.pair_rollback t hb (each _ hz.1 (fun bad => range (.inl bad)))
    (each _ hz.2 (fun bad => range (.inr bad))),good⟩

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
