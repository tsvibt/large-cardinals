module

public import Cardinals.Triples.ArithTruth

/-!
# Comparison of inputs preserves both arithmetic signs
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
namespace ArithmeticRecord
open Records OnePair
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}
namespace Trial
variable (D : Trial V)

theorem present_better (ok : Active D.t x p) (inc : Includes D.w x u v) : Better x u v := by
  let X : Labels (carrier D.w) := ⟨x,ok.1.1.1⟩
  have live := live_of D.hb (.unit D.t (point D.t D.B D.H)) (x := X) (y := X)
    (by rw [Action.unit_apply]; exact D.t.table.le_refl _)
    (fun e => ok.2 (congrArg Subtype.val e))
  have eq : leq D.w x x := (D.t.2.1 _ ok.1.1.1).2.2
  have law := inc _ x live
  rw [jump,ite_eq_left eq,jump,ite_eq_left eq] at law
  exact law

theorem increase (ok : Active D.t x p) (tag : i = 2 ∨ i = 3)
    (hit : ⟪i,r,s,u,v⟫ ∈ data (D.layout.template x p))
    {a b : V} (ha : D.pool.valid D.w x a) (hb' : D.pool.valid D.w x b)
    (ua : Includes D.w x u a) (vb : Includes D.w x v b) :
    ⟪i,r,s,a,b⟫ ∈ data (D.layout.template x p) := by
  rw [D.table,D.tagged tag] at hit ⊢
  have left := D.present_better ok ua
  have right := D.present_better ok vb
  refine ⟨hit.1,hit.2.1,(Slots.prod_valid D.L D.L _ _ _).mpr ⟨ha,hb'⟩,?_⟩
  have vals := hit.2.2.2
  simpa only [lower,side,truth,Cell.arithmetic,pi₁_pair,pi₂_pair,left.1,right.1,
    left.field Syntax.lt4.le,right.field Syntax.lt4.le] using vals

theorem old (ok : Active D.t x p) (live : Live D.w f x y)
    (fix : Fixes D.w f (atPos D.t p 0)) (tag : i = 2 ∨ i = 3)
    (hu : D.pool.valid D.w y u) (hv : D.pool.valid D.w y v)
    (low : ¬Outside D.w (D.layout.template x p) ⟪u,v⟫)
    (yes : Answer D.w (D.layout.template y (move D.t f p)) i ⟪r,s,u,v⟫) :
    Answer D.w (D.layout.template y (move D.t (code D.w 0 0) p)) i ⟪r,s,u,v⟫ := by
  let q := move D.t f p
  have src := ok.1.1
  obtain ⟨moved,good⟩ := src.push D.hb live
  have hold := fix _ src.2.1.1 src.2.2.2.1
  have mem : zget f (π₁ p) ∈ carrier D.w := by
    obtain ⟨j,rfl⟩ := (action_iff (t := D.t) D.hb).mp live.1
    rw [eval_action j ⟨_,src.2.1.1⟩]
    exact (j.fn ⟨_,src.2.1.1⟩).property
  have le : leq D.w (π₁ p) (π₁ q) :=
    before_trans D.t src.2.1.1 mem moved.1.1 hold.2 moved.2.1.1
  have no : ¬Outside D.w (D.layout.template y q) ⟪u,v⟫ := by
    simp only [Outside,D.address,pi₁_pair,pi₂_pair] at low ⊢
    exact fun bad => low (bad.imp
      (before_trans D.t src.2.1.1 moved.1.1 ((D.pool.valid_iff _ _ _).mp hu).2.1 le)
      (before_trans D.t src.2.1.1 moved.1.1 ((D.pool.valid_iff _ _ _).mp hv).2.1 le))
  simp only [Answer,pi₂_pair] at yes
  have hit := (yes.resolve_left (fun h => no h.1)).2
  rw [D.table,D.tagged tag] at hit
  have dest : Active D.t y p := by
    have next := (src.push D.hb (live_unit D.t D.hb src.1 live)).2
    rw [ok.1.2] at next
    exact ⟨next,live.2.2.1⟩
  rw [ok.1.2]
  exact (D.answer dest tag hit.1 hit.2.1 hit.2.2.1).mpr hit.2.2.2.2


end Trial

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
