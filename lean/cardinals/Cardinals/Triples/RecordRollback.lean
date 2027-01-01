module

public import Cardinals.Triples.RecordOrder

/-!
# Rollback from the old lower range to the all-slot comparison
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

theorem immediate (m : M.Meaning) (roll : M.Return) {X Y : Labels (carrier w)}
    (ok : M.dom.valid X p) (j : Action t (point t B H))
    (fix : t.table.Fix j.fn (point t (M.head.spine p) 0))
    (le : t.table.le (j.fn X) Y) (vis : Y ≠ t.table.e) :
    M.AtTime Y (M.dom.push j X Y p) (M.dom.extend X Y p) := by
  have live := live_of hb j le vis
  have unitLive := live_unit t hb X.property live
  obtain ⟨out,out',back⟩ := roll.rollback X p ok _ Y live (fixes_of j fix)
  intro S col eq z hz
  have useZ : (Cell.pairs t k B H hb d h).valid (point t S 0) z := by
    change (Cell.pairs t k B H hb d h).valid (coord t S 0) z
    rwa [eq]
  have src := M.laws.image ok live
  have dst := M.laws.image ok unitLive
  rw [← eq] at src dst
  have l := m.literal S _ _ col src useZ
  have r := m.literal S _ _ col dst useZ
  rw [eq] at l r
  have answer (i : V) (tag : i = 2 ∨ i = 3) :
      Answer w (M.template Y (M.dom.push j X Y p)) i (query (t := t) S z) →
      Answer w (M.template Y (M.dom.extend X Y p)) i (query (t := t) S z) := by
    by_cases high : Outside w (M.template X p) z
    · have first : Outside w (M.template Y (M.dom.push j X Y p)) z := (out z hz).mpr high
      have next : Outside w (M.template Y (M.dom.extend X Y p)) z := (out' z hz).mpr high
      simp [Answer,query,first,next]
    have lower : ¬Outside w (M.template X p) ⟪π₁ z,π₂ z⟫ := by rwa [pair_unpair]
    exact back i _ _ _ _ tag hz.1 hz.2 lower
  refine ⟨l.1.trans (Iff.trans ?_ r.1.symm),fun a =>
    r.2.1.mpr (answer 2 (.inl rfl) (l.2.1.mp a)),fun a =>
    r.2.2.mpr (answer 3 (.inr rfl) (l.2.2.mp a))⟩
  exact and_congr (not_congr ((out z hz).trans (out' z hz).symm)) Iff.rfl

theorem rollback (m : M.Meaning) (roll : M.Return)
    {X : Labels (carrier w)} (ok : M.dom.valid X p) :
    Rollback M.order (point t (M.head.spine p) 0) X p := by
  apply allSlots_rollback M.dom M.AtTime (M.head.above ok) ok
  intro j y alive i fix reach vis
  have moved := M.head.move ok j (t.table.le_refl _) alive
  have good := M.dom.push_valid j ok (t.table.le_refl _) alive
  exact M.immediate m roll good i (fix.mono (moved 0 zero_le).2) reach vis

theorem order_ready (m : M.Meaning) (roll : M.Return) (p S : V) :
    HeaderOrder M.order (M.head.spine p) S p := by
  intro x u hu eq f y fix le vy
  have vx := t.table.tie_ne_of_le (t.table.le_trans (f.grows x) le) vy
  change p = M.dom.extend x x u at eq
  have same : p = u := eq.trans (M.dom.extend_tied hu (t.table.tie_refl x) vx)
  rw [same] at fix
  exact M.rollback m roll hu f y fix le vy

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
