module

public import Cardinals.Triples.SavedFields

/-!
# Exact decoding at every rank-two query including tied times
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

theorem mark_iff (N : P.Test) (col : Column P.D.t (1+1) T)
    (hz : P.D.K.valid (point P.D.t T 0) z) :
    P.mark N (coord P.D.t T 0) p (coord P.D.t T 1) (coord P.D.t T (1+1)) z ↔
      P.read N p T z := by
  constructor
  · rintro ⟨U,cu,a,b,c,h⟩
    have a0 := (P.D.t.rep.tied (point P.D.t U 0) (point P.D.t T 0)).mp a
    have a1 := (P.D.t.rep.tied (point P.D.t U 1) (point P.D.t T 1)).mp b
    have up : Raised P.D.t (1+1) U T := by
      refine ⟨?_,(P.D.t.rep.le (point P.D.t U (1+1)) (point P.D.t T (1+1))).mp c⟩
      intro j lt
      rcases (lt_succ_iff_le.mp lt).lt_or_eq with small|rfl
      · have eq : j = 0 := by simpa using small
        rw [eq]
        exact a0
      exact a1
    have v := P.tied_valid hz (P.D.t.table.tie_symm a0) cu.start
    have rd := OnePair.Read.enlarge h col v up
    rwa [P.D.K.extend_tied v a0 col.start] at rd
  intro h
  have self (i : V) := (P.D.t.2.1 _ (point P.D.t T i).property).2.2
  exact ⟨T,col,⟨self _,self _⟩,⟨self _,self _⟩,self _,h⟩

theorem writes (ok : P.valid (coord P.D.t T 0) p) :
    P.plan.Writes P.Y T p (left p) (right p) (arg p) := by
  intro X col _ b z hz low
  have eq : b = p := P.unit_shift ok
  rw [eq] at low ⊢
  change ¬Outside P.D.w (P.layout.template (coord P.D.t X 0) p) z at low
  rw [Outside,P.address] at low
  have lower : P.D.lower (face p) z := low
  have law (i : V) (tag : i = 2 ∨ i = 3) :
      P.plan.RawAt X p z i ↔ P.answers (coord P.D.t X 0) p (coord P.D.t X 1)
        (coord P.D.t X (1+1)) z i := by
    change ⟪i,Plan.query (t := P.D.t) X z⟫ ∈ data (P.layout.template _ _) ↔ _
    rw [Plan.query,pair_unpair,P.table,P.tagged tag]
    exact ⟨fun h => h.2.2.2.2,fun h =>
      ⟨(point P.D.t X 1).property,(point P.D.t X (1+1)).property,hz,lower,h⟩⟩
  refine ⟨(law 2 (.inl rfl)).trans ?_,(law 3 (.inr rfl)).trans ?_⟩
  · norm_num [answers]
    rw [← show (1+1 : V) = 2 by norm_num]
    exact P.mark_iff (p := p) P.Y.neg col hz
  norm_num [answers]
  rw [← show (1+1 : V) = 2 by norm_num]
  exact P.mark_iff (p := p) P.Y.pos col hz

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
