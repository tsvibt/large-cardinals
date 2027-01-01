module

public import Cardinals.Triples.RecordProgram

/-!
# A single saved table supplies both orientations of the one-pair rule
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
    {hb : (point t B H).val = LabelsPA.base w} {d : LabelsPA.Filter V}
namespace Plan
variable {M : Records.Plan t k B H hb d h}
open Signs
variable {F : Slots t (point t B H)} {m T W O D q : V}
namespace Request
variable (J : Request M F r m)

variable {R : RankTest (M.dom.prod (Cell.pairs t k B H hb d h)) (1+1)}
    {P Q : RankTest (F.prod (Cell.pairs t k B H hb d h)) r}

def Side (R : RankTest (M.dom.prod (Cell.pairs t k B H hb d h)) (1+1))
    (P Q : RankTest (F.prod (Cell.pairs t k B H hb d h)) r) :=
  (R = M.pos ∧ P = J.Y.pos ∧ Q = J.Y.neg) ∨
    (R = M.neg ∧ P = J.Y.neg ∧ Q = J.Y.pos)

theorem signed (cert : M.Ready) (side : J.Side R P Q) (writes : M.Writes J.Y T a O D q)
    (col : Column t (1+1) S) (le : t.table.le (point t T 0) (point t S 0))
    (ok : M.dom.valid (point t S 0) p)
    (eq : M.dom.extend (point t T 0) (point t S 0) a = p)
    (hz : (Cell.pairs t k B H hb d h).valid (point t S 0) z)
    (gate : M.guard.holds S ⟪p,z⟫) :
    R.holds S ⟪p,z⟫ ↔ OnePair.Read (priorOrder t k B H hb d h)
      (lowInputs t k B H hb d h) Q (M.start a) O D q S z := by
  subst p
  obtain ⟨low,pos,neg⟩ := M.raw_at cert col ok hz gate
  have law := writes S col le z hz low
  rcases side with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact pos.trans law.1
  exact neg.trans law.2

def rule (cert : M.Ready) (side : J.Side R P Q) :
    OnePair.Rule J.past M.guard R (J.pull P) (J.pull Q) F m where
  low := lowInputs t k B H hb d h
  params := J.params
  P := P
  Q := Q
  order := priorOrder t k B H hb d h
  ir := J.ir
  rh := J.rh
  base := J.originColumn
  tr := (inputs t k B H hb d h).pair_trans t hb
  up := by
    apply increasing_of_right
    rcases side with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact J.inc.1
    exact J.inc.2
  down := by
    apply increasing_of_right
    rcases side with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact J.inc.2
    exact J.inc.1
  no := by
    rcases side with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact J.safe.excludes J.context
    exact J.safe.flip.excludes J.context
  decode := by
    intro T W a z path ok old hz gate
    obtain ⟨O,D,q,av,first,last,cut,hq,eq,params,writes⟩ := J.saved path.source ok old
    have le := t.table.le_trans cut (t.table.le_of_lt ((first.trans last).sep zero_le zero_le))
    have short := J.ir.trans J.rh.le
    obtain ⟨roll,low⟩ := M.input_rollback cert (path.source.truncate short) ok hz gate le
    refine ⟨O,D,q,M.start a,av,first,last,M.head.above ok,cut,hq,roll,low,eq ▸ params,
      ?_,?_,?_,?_⟩
    · rw [J.pull_hit,eq]
      exact id
    · rw [J.pull_hit,eq]
      exact id
    · exact (J.signed cert side writes (path.source.truncate short) (t.table.le_refl _) ok
        (M.dom.extend_tied ok (t.table.tie_refl _) path.source.start) hz gate).mp
    have tw := t.table.le_of_lt (path.edge.sep zero_le zero_le)
    have pass := M.guard.pass path.edge short (J.room path.source ok old)
      ((M.dom.prod_valid _ _ _ _).mpr ⟨ok,hz⟩) gate
    rw [Slots.prod_extend] at pass
    exact (J.signed cert side writes (path.target.truncate short) tw
      (M.dom.extend_valid ok tw path.target.start) rfl
      ((Cell.pairs t k B H hb d h).extend_valid hz tw path.target.start) pass).mpr

end Request
end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
