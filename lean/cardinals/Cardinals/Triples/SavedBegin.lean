module

public import Cardinals.Triples.SavedSeed

/-!
# Construct a valid header and its past from actual earlier columns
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

/-- Choose the storage boundary independently of the spine. Only its strict
position between the base and the first spine coordinate matters. -/
theorem begin_cut_at (G : P.Program m)
    (b : Labels (carrier P.D.w)) (large : P.D.t.table.lt (point P.D.t P.D.B P.D.H) b)
    (left0 : P.D.t.table.lt b (point P.D.t O 0))
    (atO : Available P.D.t P.D.H P.D.h P.D.B O)
    (od : Edge P.D.t P.D.h O A) (dt : Edge P.D.t P.D.h A S)
    (hq : P.F.valid (point P.D.t O 0) q) (held : G.params.holds O q) :
    ∃ p, P.valid (coord P.D.t S 0) p ∧ (P.request G).past.holds S p ∧
      P.current.get (coord P.D.t S 0) p = P.F.extend (point P.D.t O 0) (point P.D.t S 0) q ∧
      level P.D.w b (π₁ (face p)) ∧
      level P.D.w (coord P.D.t O 5) (atPos P.D.t (face p) 5) := by
  let j := Action.unit P.D.t (point P.D.t P.D.B P.D.H)
  have high := (lt_add_one (5 : V)).le.trans P.D.high
  let a := Begin.seed P.D 5 b O
  let o := Begin.seed P.D P.D.h b O
  let d := Begin.seed P.D P.D.h b A
  let p := ⟪a,o,d,q⟫
  have aa : face p = a := by simp only [face,p,pi₁_pair]
  have oo : before p = o := by simp only [before,p,pi₂_pair,pi₁_pair]
  have dd : after p = d := by simp only [after,p,pi₂_pair,pi₁_pair]
  have qq : arg p = q := by simp only [arg,p,pi₂_pair]
  have front := od.trans dt
  obtain ⟨ca,sa,cut⟩ := Begin.seed_cut P.D 5 high b large left0 front
  obtain ⟨co,so⟩ := Begin.seed_ok P.D _ le_rfl b large left0 front
  obtain ⟨cd,sd⟩ := Begin.seed_ok P.D _ le_rfl b large
    (P.D.t.table.lt_trans left0 (od.sep zero_le zero_le)) dt
  have la : Active P.D.t (coord P.D.t S 0) (face p) := by rw [aa]; exact ca
  have lo : Wide.Active P.D.t P.D.h (coord P.D.t S 0) (before p) := by rw [oo]; exact co
  have ld : Wide.Active P.D.t P.D.h (coord P.D.t S 0) (after p) := by rw [dd]; exact cd
  have fa : j.Sends 5 O (spine p) := by rw [spine,aa]; exact sa
  have fo : j.Sends P.D.h O (left p) := by rw [left,oo]; exact so
  have fd : j.Sends P.D.h A (right p) := by rw [right,dd]; exact sd
  have edge := send_edge od lo.1.1.col ld.1.1.col fo fd
  have loc := send_avail atO G.start edge.source fo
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
  have topTie : P.D.t.table.tie (point P.D.t O 5) (point P.D.t (spine p) 5) := by
    simpa only [j,Action.unit_apply] using fa 5 le_rfl
  have baseTie : level P.D.w b (π₁ (face p)) := by
    rw [aa]
    exact cut
  refine ⟨p,⟨la,lo,ld,edge,v⟩,⟨loc,into,?_,yes⟩,?_,baseTie,
    (P.D.t.rep.tied (point P.D.t O 5) (point P.D.t (spine p) 5)).mpr topTie⟩
  · refine P.situated_of_aligned ?_ (edge.trans into)
    intro i hi
    exact (P.D.t.rep.tied (point P.D.t (spine p) i) (point P.D.t (left p) i)).mpr
      (P.D.t.table.tie_trans (P.D.t.table.tie_symm (fa i hi)) (fo i (hi.trans high)))
  change P.F.extend (P.atLeft p) (point P.D.t S 0) (arg p) = _
  rw [← same]
  exact P.F.extend_push j hq (fo 0 zero_le).1 edge.source.start
    (P.D.t.table.le_of_lt ((edge.trans into).sep zero_le zero_le)) dt.target.start

theorem begin_cut (G : P.Program m) (av : Available P.D.t P.D.H P.D.h P.D.B X)
    (early : Edge P.D.t P.D.h X O) (od : Edge P.D.t P.D.h O A) (dt : Edge P.D.t P.D.h A S)
    (hq : P.F.valid (point P.D.t O 0) q) (held : G.params.holds O q) :
    ∃ p, P.valid (coord P.D.t S 0) p ∧ (P.request G).past.holds S p ∧
      P.current.get (coord P.D.t S 0) p = P.F.extend (point P.D.t O 0) (point P.D.t S 0) q ∧
      level P.D.w (coord P.D.t X 0) (π₁ (face p)) ∧
      level P.D.w (coord P.D.t O 5) (atPos P.D.t (face p) 5) :=
  P.begin_cut_at G (point P.D.t X 0) av.start (early.sep zero_le zero_le)
    (av.next early) od dt hq held

theorem begin_record (G : P.Program m) (av : Available P.D.t P.D.H P.D.h P.D.B X)
    (early : Edge P.D.t P.D.h X O) (od : Edge P.D.t P.D.h O A) (dt : Edge P.D.t P.D.h A S)
    (hq : P.F.valid (point P.D.t O 0) q) (held : G.params.holds O q) :
    ∃ p, P.valid (coord P.D.t S 0) p ∧ (P.request G).past.holds S p ∧
      P.current.get (coord P.D.t S 0) p = P.F.extend (point P.D.t O 0) (point P.D.t S 0) q := by
  obtain ⟨p,ok,past,get,_⟩ := P.begin_cut G av early od dt hq held
  exact ⟨p,ok,past,get⟩

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
