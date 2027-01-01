module

public import Cardinals.Triples.SavedMove

/-!
# Inclusion in all input slots and growth of either answer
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
namespace SavedRecord
open Records OnePair ArithmeticRecord
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A O W Z m n k : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}
namespace Job
variable (P : Job V)

abbrev filter := Plan.inputs P.D.t 5 P.D.B P.D.H P.D.hb (plain V) P.D.h

theorem mark_up (N : P.Test) {X : Labels (carrier P.D.w)}
    (hu : P.D.K.valid X u) (hv : P.D.K.valid X v) (inc : P.R.rel X u v)
    (hit : P.mark N X p r s u) : P.mark N X p r s v := by
  obtain ⟨T,col,hx,key,cap,rd⟩ := hit
  have tie := P.D.t.table.tie_symm ((P.D.t.rep.tied (point P.D.t T 0) X).mp hx)
  have rel := P.R.move (.unit P.D.t (point P.D.t P.D.B P.D.H)) X (point P.D.t T 0) u v
    hu hv inc (by simpa using tie.1) col.start
  change P.R.rel _ (P.D.K.extend X (point P.D.t T 0) u) (P.D.K.extend X (point P.D.t T 0) v) at rel
  rw [P.D.K.extend_tied hu tie col.start,P.D.K.extend_tied hv tie col.start] at rel
  exact ⟨T,col,hx,key,cap,OnePair.Read.increase rd (P.filter.pair_trans P.D.t P.D.hb)
    (P.tied_valid hu tie col.start) (P.tied_valid hv tie col.start) rel⟩

theorem increase (ok : P.valid x p) (tag : i = 2 ∨ i = 3)
    (hit : ⟪i,r,s,u,v⟫ ∈ data (P.layout.template x p))
    {a b : V} (ha : P.D.pool.valid P.D.w x a) (hb' : P.D.pool.valid P.D.w x b)
    (ua : Includes P.D.w x u a) (vb : Includes P.D.w x v b) :
    ⟪i,r,s,a,b⟫ ∈ data (P.layout.template x p) := by
  rw [P.table,P.tagged tag] at hit ⊢
  let X : Labels (carrier P.D.w) := ⟨x,ok.1.1.1.1⟩
  have good := (P.D.L.prod_valid P.D.L X a b).mpr ⟨ha,hb'⟩
  have rel : P.R.rel X ⟪u,v⟫ ⟪a,b⟫ := by
    change (P.filter.comparison P.D.t P.D.hb).rel X (π₁ ⟪u,v⟫) (π₁ ⟪a,b⟫) ∧
      (P.filter.comparison P.D.t P.D.hb).rel X (π₂ ⟪u,v⟫) (π₂ ⟪a,b⟫)
    simp only [pi₁_pair,pi₂_pair]
    exact ⟨(P.filter.includes_iff P.D.t P.D.hb (x := X)).mp ua,
      (P.filter.includes_iff P.D.t P.D.hb (x := X)).mp vb⟩
  have inc (N : P.Test) := P.mark_up (p := p) (r := r) (s := s) N hit.2.2.1 good rel
  refine ⟨hit.1,hit.2.1,good,?_,hit.2.2.2.2.imp (fun h => ⟨h.1,inc _ h.2⟩)
    (fun h => ⟨h.1,inc _ h.2⟩)⟩
  simpa only [Trial.lower,pi₁_pair,pi₂_pair,(P.D.present_better ok.1 ua).1,
    (P.D.present_better ok.1 vb).1] using hit.2.2.2.1

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
