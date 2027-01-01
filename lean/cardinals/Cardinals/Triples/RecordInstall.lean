module

public import Cardinals.Triples.RecordAdmission

/-!
# Installing an admitted label

The two storage tests are run on headers. The conclusion is about
the actual extension of the label enumerated at the starting time.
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

variable {past : RankTest M.dom h} {m : V}
    {A D : RankTest (M.dom.prod (Cell.pairs t k B H hb d h)) r}

def EligiblePast (past : RankTest M.dom h) :=
  ∀ ⦃X q⦄, Column t h X → M.dom.valid (point t X 0) q → past.holds X q →
    Position t (M.head.spine q) X k (k+1)

theorem prepared (cert : M.Ready) (eligible : M.EligiblePast past) :
    Prepared past M.head M.guard M.pos M.neg M.order :=
  ⟨M.guard_up,M.pos_up,M.neg_up,fun X q col ok yes =>
    ⟨eligible col ok yes,M.order_ready cert.meaning (M.returns cert.fields) q X⟩⟩

theorem install_record (cert : M.Ready) (eligible : M.EligiblePast past)
    (cost : Costs past M.guard M.pos M.neg A D m) (rh : r < h)
    (path : Chain t h (m+1+1+m+1+1) S U)
    (ok : M.dom.valid (point t S 0) p) (old : past.holds S p) :
    (Cell.guard t k B H hb d h).holds U
      ((Cell.domainAt t k B H hb d h).extend (point t S 0) (point t U 0)
        (M.index (coord t S 0) p)) := by
  have saved := OnePair.install cost M.head (M.prepared cert eligible) rh M.mid M.high path ok old
  have le := t.table.le_of_lt (path.edge.sep zero_le zero_le)
  have good := M.dom.extend_valid ok le path.target.start
  have up := past.pass path.edge le_rfl (cost.room path.source ok old) ok old
  have eq : (Cell.domainAt t k B H hb d h).extend (point t S 0) (point t U 0)
      (M.index (coord t S 0) p) = M.index (coord t U 0)
        (M.dom.extend (point t S 0) (point t U 0) p) :=
    M.push_index cert ok (.unit t (point t B H)) (by simpa using le) path.target.start
  rw [eq]
  exact (M.qualify cert (S := U) good).mpr ⟨saved,eligible path.target good up⟩

theorem install_from_rules {F : Slots t (point t B H)} (cert : M.Ready)
    (eligible : M.EligiblePast past)
    (pos : OnePair.Rule past M.guard M.pos A D F m) (neg : OnePair.Rule past M.guard M.neg D A F m)
    (start : OpenStart past)
    (clash : ∀ ⦃T W a z⦄, Chain t h m T W → M.dom.valid (point t T 0) a →
      past.holds T a → (Cell.pairs t k B H hb d h).valid (point t T 0) z →
      M.guard.holds T ⟪a,z⟫ → A.K.holds T ⟪a,z⟫ → D.K.holds T ⟪a,z⟫ → False)
    (path : Chain t h (m+1+1+m+1+1) S U)
    (ok : M.dom.valid (point t S 0) p) (old : past.holds S p) :
    (Cell.guard t k B H hb d h).holds U
      ((Cell.domainAt t k B H hb d h).extend (point t S 0) (point t U 0)
        (M.index (coord t S 0) p)) :=
  M.install_record cert eligible (OnePair.Rule.costs pos neg start clash) pos.rh path ok old

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
