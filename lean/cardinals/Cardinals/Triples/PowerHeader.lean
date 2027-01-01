module

public import Cardinals.Triples.PowerFace

/-!
# Install at a fixed earlier spine using parameters at a later time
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
open Prior.TrialOrder
open Prior.TrialOrder.Named.Raw
namespace Job
variable (P : Job V)

theorem begin_earlier (G : P.Program m) (av : Available P.D.t P.D.H P.D.h P.D.B O)
    (b : Labels (carrier P.D.w)) (large : P.D.t.table.lt (point P.D.t P.D.B P.D.H) b)
    (ha : usable P.D O u) (pos : ¬leq P.D.w (π₁ u) (base P.D.w))
    (below : ¬leq P.D.w (boundary u) b)
    (od : Edge P.D.t P.D.h O A) (dt : Edge P.D.t P.D.h A S)
    (hq : P.F.valid (point P.D.t O 0) q) (held : G.params.holds O q) :
    ∃ p, P.valid (coord P.D.t S 0) p ∧ (P.request G).past.holds S p ∧
      P.current.get (coord P.D.t S 0) p = P.F.extend (point P.D.t O 0) (point P.D.t S 0) q ∧
      level P.D.w b (π₁ (face p)) ∧
      level P.D.w (π₁ u) (atPos P.D.t (face p) 5) := by
  obtain ⟨left0,a,ca,sa,low,cut,top⟩ := earlier_face P.D av (od.trans dt) ha pos b large below
  let j := Action.unit P.D.t (point P.D.t P.D.B P.D.H)
  let o := Begin.seed P.D P.D.h b O
  let d := Begin.seed P.D P.D.h b A
  let p := ⟪a,o,d,q⟫
  have aa : face p = a := by simp only [face,p,pi₁_pair]
  have oo : before p = o := by simp only [before,p,pi₂_pair,pi₁_pair]
  have dd : after p = d := by simp only [after,p,pi₂_pair,pi₁_pair]
  have qq : arg p = q := by simp only [arg,p,pi₂_pair]
  have front := od.trans dt
  obtain ⟨co,so⟩ := Begin.seed_ok P.D _ le_rfl b large left0 front
  obtain ⟨cd,sd⟩ := Begin.seed_ok P.D _ le_rfl b large
    (P.D.t.table.lt_of_lt_of_le left0 (P.D.t.table.le_of_lt (od.sep zero_le zero_le))) dt
  have la : ArithmeticRecord.Active P.D.t (coord P.D.t S 0) (face p) := by rw [aa]; exact ca
  have lo : Wide.Active P.D.t P.D.h (coord P.D.t S 0) (before p) := by rw [oo]; exact co
  have ld : Wide.Active P.D.t P.D.h (coord P.D.t S 0) (after p) := by rw [dd]; exact cd
  have fo : j.Sends P.D.h O (left p) := by rw [left,oo]; exact so
  have fd : j.Sends P.D.h A (right p) := by rw [right,dd]; exact sd
  have edge := send_edge od lo.1.1.col ld.1.1.col fo fd
  have loc := send_avail av G.start edge.source fo
  have into : Edge P.D.t P.D.h (right p) S :=
    send_edge dt edge.target dt.target fd (fun i _ => by
      rw [Action.unit_apply]; exact P.D.t.table.tie_refl _)
  have tie : P.D.t.table.tie (point P.D.t O 0) (P.atLeft p) := by
    simpa only [j,Action.unit_apply] using fo 0 zero_le
  have v := P.F.push_valid j hq (fo 0 zero_le).1 edge.source.start
  have yes := G.params.image (od.source.truncate P.rh.le) (edge.source.truncate P.rh.le)
    hq j (fo.mono P.rh.le) held
  have same : P.F.push j (point P.D.t O 0) (P.atLeft p) q = arg p := by
    rw [qq]
    exact P.F.extend_tied hq tie edge.source.start
  change G.params.holds (left p) (P.F.push j (point P.D.t O 0) (P.atLeft p) q) at yes
  rw [same] at v yes
  have loc' : P.situated S p := by
    unfold situated spine
    rw [aa]
    exact ⟨(P.D.t.rep.le _ _).mpr (P.D.t.table.le_trans low tie.1),sa⟩
  refine ⟨p,⟨la,lo,ld,edge,v⟩,⟨loc,into,loc',yes⟩,?_,by rw [aa]; exact cut,by rw [aa]; exact top⟩
  change P.F.extend (P.atLeft p) (point P.D.t S 0) (arg p) = _
  rw [← same]
  exact P.F.extend_push j hq (fo 0 zero_le).1 edge.source.start
    (P.D.t.table.le_of_lt ((edge.trans into).sep zero_le zero_le)) dt.target.start

theorem obtain_earlier (G : P.Program m) (av : Available P.D.t P.D.H P.D.h P.D.B O)
    (b : Labels (carrier P.D.w)) (large : P.D.t.table.lt (point P.D.t P.D.B P.D.H) b)
    (ha : usable P.D O u) (pos : ¬leq P.D.w (π₁ u) (base P.D.w))
    (below : ¬leq P.D.w (boundary u) b)
    (od : Edge P.D.t P.D.h O A) (dt : Edge P.D.t P.D.h A S)
    (hq : P.F.valid (point P.D.t O 0) q) (held : G.params.holds O q)
    (front : Chain P.D.t P.D.h (m+1+1+m+1+1) S T) :
    ∃ i, P.Deployed m T (P.F.extend (point P.D.t O 0) (point P.D.t T 0) q) i ∧
      level P.D.w b (boundary i) ∧ level P.D.w (π₁ u) (π₁ i) := by
  obtain ⟨p,ok,past,get,cut,topTie⟩ := P.begin_earlier G av b large ha pos below od dt hq held
  have result := P.at_target G front ok past
  let j := Action.unit P.D.t (point P.D.t P.D.B P.D.H)
  have le : P.D.t.table.le (j.fn (point P.D.t S 0)) (point P.D.t T 0) := by
    rw [Action.unit_apply]
    exact P.D.t.table.le_of_lt (front.edge.sep zero_le zero_le)
  have eq : P.F.extend (point P.D.t S 0) (point P.D.t T 0) (P.current.get (coord P.D.t S 0) p) =
      P.F.extend (point P.D.t O 0) (point P.D.t T 0) q := by
    rw [get]
    exact P.F.push_extend j hq (P.D.t.table.le_of_lt ((od.trans dt).sep zero_le zero_le))
      dt.target.start le front.target.start
  rw [eq] at result
  have le0 := P.D.t.table.le_of_lt (front.edge.sep zero_le zero_le)
  have good := P.plan.dom.extend_valid (x := point P.D.t S 0) (y := point P.D.t T 0)
    (a := p) ok le0 front.target.start
  have old := (P.request G).past.pass front.edge le_rfl
    ((P.request G).room front.source ok past) ok past
  have same : P.plan.dom.extend (point P.D.t S 0) (point P.D.t T 0) p = p := P.unit_shift ok
  rw [same] at good old
  have move := P.current.move j (point P.D.t S 0) (point P.D.t T 0) p ok le front.target.start
  change P.current.get (coord P.D.t T 0) (P.plan.dom.extend _ _ p) = _ at move
  rw [same] at move
  have shown := P.plan.here (P.admit good).2.1
  refine ⟨_,⟨result,G,p,good,old,move.trans eq,rfl⟩,?_,?_⟩
  · have addr : boundary (P.plan.index (coord P.D.t T 0) p) = π₁ (face p) :=
      (P.plan.addr shown).trans (P.address _ p)
    rw [addr]
    exact cut
  have high : π₁ (P.plan.index (coord P.D.t T 0) p) = atPos P.D.t (face p) 5 :=
    (P.plan.split shown).1.trans (P.top _ p)
  rw [high]
  exact topTie

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
