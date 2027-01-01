module

public import Cardinals.Triples.RecordExact

/-!
# The lower range is preserved in both directions

The boundary at the destination is strictly below the first
coordinate there. Its image is therefore visible. This is the
hypothesis needed for strict transport of input tops below it.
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
namespace Layout
variable (M : Layout t k B H hb d h)

open Plan
variable {X Y : Labels (carrier w)}

theorem compare_top (fields : M.Fields) (ok : M.dom.valid X p)
    (hu : (Cell.domainAt t k B H hb d h).valid X u)
    (f : Action t (point t B H)) (le : t.table.le (f.fn X) Y) (vy : Y ≠ t.table.e) :
    leq w (boundary (M.template Y (M.dom.push f X Y p)))
        (π₁ ((Cell.domainAt t k B H hb d h).push f X Y u)) ↔
      leq w (boundary (M.template X p)) (π₁ u) := by
  let L := Cell.domainAt t k B H hb d h
  let q := M.dom.push f X Y p
  have good := M.dom.push_valid f ok le vy
  have next := L.push_valid f hu le vy
  let A : Labels (carrier w) := ⟨_,fields.address X p ok⟩
  let C : Labels (carrier w) := ⟨_,fields.address Y q good⟩
  let I : Labels (carrier w) := ⟨π₁ u,(((pool t k B H hb d h).valid_iff _ _ _).mp hu).2.1⟩
  let J : Labels (carrier w) :=
    ⟨π₁ (L.push f X Y u),(((pool t k B H hb d h).valid_iff _ _ _).mp next).2.1⟩
  have live := live_of hb f le vy
  have a : level w C (zget (code w f.length f.code) A) := fields.boundary_move _ _ ok _ _ live
  have i : level w J (zget (code w f.length f.code) I) :=
    (((Ground.policy t H B (Cell.policy t k B H hb d h)).restricted.ordered.signed.stable t
      hu _ _ live)).1
  rw [eval_action f A] at a
  rw [eval_action f I] at i
  have ac := (t.rep.tied C (f.fn A)).mp a
  have ij := (t.rep.tied J (f.fn I)).mp i
  have small : t.table.lt C (point t (M.head.spine q) 0) := fun bad =>
    fields.lower Y q good ((t.rep.le _ C).mpr bad)
  have vis := t.table.tie_ne_of_le ac.2 (t.table.ne_of_lt small)
  refine ⟨fun high => ?_,fun high => (t.rep.le C J).mpr
    (t.table.le_trans ac.1 (t.table.le_trans (f.map.le ((t.rep.le A I).mp high)) ij.2))⟩
  by_contra low
  have lt : t.table.lt I A := fun bad => low ((t.rep.le A I).mpr bad)
  exact f.map.lt lt (t.table.tie_ne_of_le (f.map.le (t.table.le_of_lt lt)) vis)
    (t.table.le_trans ac.2 (t.table.le_trans ((t.rep.le C J).mp high) ij.1))

theorem prod_any (L K : Slots t (point t B H)) (f : Action t (point t B H))
    (X Y : Labels (carrier w)) (a : V) :
    (L.prod K).push f X Y a = ⟪L.push f X Y (π₁ a),K.push f X Y (π₂ a)⟫ := rfl

theorem outside_iff (fields : M.Fields) (ok : M.dom.valid X p)
    (hz : (Cell.pairs t k B H hb d h).valid X z)
    (f : Action t (point t B H)) (le : t.table.le (f.fn X) Y) (vy : Y ≠ t.table.e) :
    Outside w (M.template Y (M.dom.push f X Y p))
      ((Cell.pairs t k B H hb d h).push f X Y z) ↔ Outside w (M.template X p) z := by
  unfold Outside
  simp only [Cell.pairs,prod_any,pi₁_pair,pi₂_pair]
  exact or_congr (M.compare_top fields ok hz.1 f le vy) (M.compare_top fields ok hz.2 f le vy)

end Layout
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
