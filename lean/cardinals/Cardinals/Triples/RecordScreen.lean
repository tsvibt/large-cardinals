module

public import Cardinals.Triples.RecordDenials

/-!
# Both row checks before admission

The row being tested is represented at every image, but only its
inputs are assumed to be members of the enumerated domain.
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

theorem eligible (m : M.Meaning) (ok : M.src.ok (coord t S 0) p)
    (e : M.Shows (coord t S 0) p a) (above : π₁ a ≠ base w) :
    Cell.Eligible t k S a ↔ Position t (M.head.spine p) S k (k+1) := by
  rw [Cell.Eligible,M.spine e,m.prefixEq _ _ ok,or_iff_right above]

theorem column_check (m : M.Meaning) (roll : M.Return)
    (ok : M.src.ok (coord t S 0) p) (rep : M.Represents (coord t S 0) p a)
    (above : π₁ a ≠ base w) (hz : (Cell.pairs t k B H hb d h).valid (point t S 0) z)
    (low : ¬Outside w a z) :
    Row.GoodAt t B H hb d h (Cell.full t k B H hb d) S ⟪a,z⟫ := by
  intro _ col qa qu qv
  simp only [pi₁_pair,pi₂_pair] at qa qu qv
  have ready := (M.eligible m ok (M.here rep) above).mp qa.2
  have bits := (M.first_exact rep).mp qa.1
  have kh := (lt_add_one k).le.trans M.high
  have short := col.truncate (M.short.trans kh)
  have gate := (m.literal S p z short ok hz).1.mpr
    ⟨mt (M.outside (M.here rep) z).mpr low,qu.1,qv.1⟩
  constructor
  · intro U path both
    obtain ⟨W,edge,_⟩ := path.split
    have hits := M.hits m ok (M.here rep) short hz
    have one : 0+1 ≤ h := by
      rw [zero_add]
      exact (lt_add_one _).le.trans (M.short.trans kh)
    exact first_filter M.head M.short ready kh one edge ok bits.1 hz gate
      (hits.1.mp both.1) (hits.2.mp both.2)
  intro both
  have misses := M.denials m ok rep hz
  exact second_filter (M.head.above (x := point t S 0) (a := p) ok)
    ready M.room (col.truncate M.high) ok bits.2 M.guard_down M.pos_up M.neg_up
    (M.order_ready m roll p S) hz gate (misses.1.mp both.1) (misses.2.mp both.2)

abbrev pool (t : Valid false (graph w) (unit w) (carrier w)) (k B H : V)
    (hb : (point t B H).val = base w) (d : LabelsPA.Filter V) (h : V) :=
  Ground.pool t H B (Cell.policy t k B H hb d h)

theorem screen (m : M.Meaning) (roll : M.Return)
    (ok : M.src.ok x p) (rep : M.Represents x p a) (above : π₁ a ≠ base w) :
    Row.Check t B H hb (Cell.shaped t k d) h (Cell.full t k B H hb d)
      ((pool t k B H hb d h).prior w x a) x a := by
  intro u hu v hv low S eq
  subst x
  exact M.column_check m roll ok rep above (z := ⟪u,v⟫)
    ((Slots.prod_valid _ _ _ _ _).mpr ⟨((pool t k B H hb d h).mem_prior _ _ _ _ _).mp hu |>.1,
      ((pool t k B H hb d h).mem_prior _ _ _ _ _).mp hv |>.1⟩) low

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
