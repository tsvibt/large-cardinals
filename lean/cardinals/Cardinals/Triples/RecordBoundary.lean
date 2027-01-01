module

public import Cardinals.Triples.RecordData

/-!
# A strict boundary stays fixed up to ties

Only tops of valid inputs enter the conversion of tied levels into
equivalent outside tests.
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

theorem legal (ok : M.src.ok x p) :
    x ∈ carrier w ∧ π₁ (M.template x p) ∈ carrier w := by
  rw [M.top]
  exact M.laws.legal ok

theorem bound_le (fields : M.Fields) (ok : M.src.ok x p) :
    leq w (boundary (M.template x p)) (coord t (M.head.spine p) 0) :=
  (t.2.2.1 _ (fields.address _ _ ok) _ (point t (M.head.spine p) 0).property).2.resolve_right
    (fields.lower _ _ ok)

theorem first_le (fields : M.Fields) (ok : M.src.ok x p) :
    leq w (coord t (M.head.spine p) 0) (π₁ (M.template x p)) :=
  before_trans t (point t _ _).property (point t _ _).property (M.legal ok).2
    ((t.rep.le _ _).mpr ((fields.prefixColumn _ _ ok).mono zero_le le_rfl)) (fields.last _ _ ok).2

theorem boundary_le (fields : M.Fields) (ok : M.src.ok x p) :
    leq w (boundary (M.template x p)) (π₁ (M.template x p)) :=
  before_trans t (fields.address _ _ ok) (point t _ _).property (M.legal ok).2
    (M.bound_le fields ok) (M.first_le fields ok)

theorem fixed_boundary (fields : M.Fields) (ok : M.src.ok x p) (l : Live w f x y)
    (fix : Fixes w f (coord t (M.head.spine p) 0)) :
    level w (boundary (M.template y (M.src.move f p))) (boundary (M.template x p)) := by
  have a := fields.address _ _ ok
  have b := fields.address _ _ (M.laws.image ok l)
  have u := fields.boundary_move _ _ ok _ _ l
  have v := fix _ a (fields.lower _ _ ok)
  have mem : zget f (boundary (M.template x p)) ∈ carrier w := by
    obtain ⟨j,rfl⟩ := (action_iff (t := t) hb).mp l.1
    rw [eval_action j ⟨_,a⟩]
    exact (j.fn ⟨_,a⟩).property
  exact ⟨before_trans t b mem a u.1 v.1,before_trans t a mem b v.2 u.2⟩

theorem outside_fixed (fields : M.Fields) (ok : M.src.ok x p) (l : Live w f x y)
    (fix : Fixes w f (coord t (M.head.spine p) 0))
    (hz : (Cell.pairs t k B H hb d h).valid y z) :
    Outside w (M.template y (M.src.move f p)) z ↔ Outside w (M.template x p) z := by
  have tie := M.fixed_boundary fields ok l fix
  have a := fields.address _ _ ok
  have b := fields.address _ _ (M.laws.image ok l)
  have same (u : V) (hu : (pool t k B H hb d h).valid w y u) :
      leq w (boundary (M.template y (M.src.move f p))) (π₁ u) ↔
      leq w (boundary (M.template x p)) (π₁ u) := by
    have c := (((pool t k B H hb d h).valid_iff _ _ _).mp hu).2.1
    exact ⟨before_trans t a b c tie.2,before_trans t b a c tie.1⟩
  exact or_congr (same _ hz.1) (same _ hz.2)

theorem returns (fields : M.Fields) : M.Return where
  rollback := by
    intro x p ok f y live fix
    have unitLive := live_unit t hb (M.legal ok).1 live
    have unitFix : Fixes w (code w 0 0) (coord t (M.head.spine p) 0) := by
      apply fixes_of (t := t) (x := point t (M.head.spine p) 0) (Action.unit t (point t B H))
      intro z _
      rw [Action.unit_apply]
      exact t.table.tie_refl _
    refine ⟨fun _ => M.outside_fixed fields ok live fix,
      fun _ => M.outside_fixed fields ok unitLive unitFix,?_⟩
    by_cases same : leq w y x
    · rw [M.laws.still ok live same,M.laws.still ok unitLive same]
      exact fun _ _ _ _ _ _ _ _ _ ans => ans
    exact fields.old _ _ ok _ _ live same fix

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
