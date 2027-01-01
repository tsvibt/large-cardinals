module

public import Cardinals.Triples.TupleFilter

/-!
# Soundness of the positive-label admission test

Inside the boundary the two arguments appear in the earlier
enumeration. Outside it the second sign is automatically true
and contradicts its own rejection.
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
namespace Row
open Signs
variable {w : V} (t : Valid false (graph w) (unit w) (carrier w)) (B H : V)
    (hb : (point t B H).val = base w) (d : LabelsPA.Filter V)
    (h : V) (Q : V → V → Prop)

variable (hq : ℒₒᵣ-relation Q) {r S a i j k m : V}

theorem screened (high : 1+1 < h)
    (ha : let L := labels t B H hb (screen t B H hb d h Q hq)
          (L.prod (L.prod L)).valid (point t S 0) a)
    (pos : π₁ (π₁ a) ≠ base w) :
    GoodAt t B H hb (screen t B H hb d h Q hq) h Q S a := by
  let D := screen t B H hb d h Q hq
  by_cases out : Outside w (π₁ a) (π₂ a)
  · intro _ col _ _ _
    have ans (i : V) : Answer w (π₁ a) i
        ⟪coord t S 1,coord t S (1+1),π₁ (π₂ a),π₂ (π₂ a)⟫ ↔ i = 3 := by
      simp [Answer,out]
    constructor
    · exact fun _ _ hit => (Syntax.lt2 (V := V)).ne ((ans 2).mp hit.1)
    exact fun miss => (reads t B H hb D).neg.conflict (col.truncate (lt_iff_succ_le.mp high))
      ha miss.2 ((ans 3).mpr rfl)
  let P := Ground.pool t H B D
  let x := point t S 0
  have test : (Ground.policy t H B D).test w (P.prior w x (π₁ a)) x (π₁ a) :=
    (P.fields t ha.1).2.2.2.2.2
  have ok : Check t B H hb d h Q (P.prior w x (π₁ a)) x (π₁ a) := ((test.2 pos).2).1
  have left := (Ground.policy t H B D).restricted.lower_mem t (x := x)
    (a := π₁ a) (u := π₁ (π₂ a)) ha.1 ha.2.1 (fun e => out (.inl e))
  have right := (Ground.policy t H B D).restricted.lower_mem t (x := x)
    (a := π₁ a) (u := π₂ (π₂ a)) ha.1 ha.2.2 (fun e => out (.inr e))
  have low : ¬Outside w (π₁ a) ⟪π₁ (π₂ a),π₂ (π₂ a)⟫ := by rwa [pair_unpair]
  have yes := ok _ left _ right low S rfl
  simp only [pair_unpair] at yes
  exact (independent t B H hb d h Q D S a).mp yes

variable (E : RankTest (labels t B H hb (screen t B H hb d h Q hq)) r) (le : r ≤ h)

theorem enforced (high : 1+1 < h) (keep : ∀ S a, E.holds S a → Q S a) :
    Positive t B H hb (screen t B H hb d h Q hq) E le := by
  constructor
  · intro S U a av path ha held pos
    exact (screened t B H hb d h Q hq high ha pos av path.source
      (keep _ _ held.1) (keep _ _ held.2.1) (keep _ _ held.2.2)).1 U path
  intro S a av col ha held pos
  exact (screened t B H hb d h Q hq high ha pos av col
    (keep _ _ held.1) (keep _ _ held.2.1) (keep _ _ held.2.2)).2

theorem on_screened (high : 1+1 < h) (keep : ∀ S a, E.holds S a → Q S a)
    (hi : i < m) (hj : j < m) (hk : k < m) :
    Safe ((allTest E m).raise le)
      ((triple (labels t B H hb (screen t B H hb d h Q hq)) m i j k hi hj hk).signs
        (reads t B H hb (screen t B H hb d h Q hq))) (0+1) :=
  coordinates t B H hb _ E le high (enforced t B H hb d h Q hq E le high keep) hi hj hk

end Row


end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
