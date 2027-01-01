module

public import Cardinals.Triples.SavedResult

/-!
# Install a record directly from the old parameter and a chain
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

def Deployed (m T q i : V) :=
  P.Result m T q i ∧ ∃ (G : P.Program m) (p : V), P.valid (coord P.D.t T 0) p ∧
    (P.request G).past.holds T p ∧ P.current.get (coord P.D.t T 0) p = q ∧
    P.plan.index (coord P.D.t T 0) p = i

/-- Choose the storage boundary independently of the spine. Only its strict
position between the base and the first spine coordinate matters. -/
theorem obtain_cut_at (G : P.Program m)
    (b : Labels (carrier P.D.w)) (large : P.D.t.table.lt (point P.D.t P.D.B P.D.H) b)
    (left0 : P.D.t.table.lt b (point P.D.t O 0))
    (atO : Available P.D.t P.D.H P.D.h P.D.B O)
    (od : Edge P.D.t P.D.h O A) (dt : Edge P.D.t P.D.h A S)
    (hq : P.F.valid (point P.D.t O 0) q) (held : G.params.holds O q)
    (front : Chain P.D.t P.D.h (m+1+1+m+1+1) S T) :
    ∃ i, P.Deployed m T (P.F.extend (point P.D.t O 0) (point P.D.t T 0) q) i ∧
      level P.D.w b (boundary i) ∧
      level P.D.w (coord P.D.t O 5) (π₁ i) := by
  obtain ⟨p,ok,past,get,cut,topTie⟩ := P.begin_cut_at G b large left0 atO od dt hq held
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

theorem obtain_cut (G : P.Program m) (av : Available P.D.t P.D.H P.D.h P.D.B X)
    (early : Edge P.D.t P.D.h X O) (od : Edge P.D.t P.D.h O A) (dt : Edge P.D.t P.D.h A S)
    (hq : P.F.valid (point P.D.t O 0) q) (held : G.params.holds O q)
    (front : Chain P.D.t P.D.h (m+1+1+m+1+1) S T) :
    ∃ i, P.Deployed m T (P.F.extend (point P.D.t O 0) (point P.D.t T 0) q) i ∧
      level P.D.w (coord P.D.t X 0) (boundary i) ∧
      level P.D.w (coord P.D.t O 5) (π₁ i) :=
  P.obtain_cut_at G (point P.D.t X 0) av.start (early.sep zero_le zero_le)
    (av.next early) od dt hq held front

theorem obtain_label (G : P.Program m) (av : Available P.D.t P.D.H P.D.h P.D.B X)
    (early : Edge P.D.t P.D.h X O) (od : Edge P.D.t P.D.h O A) (dt : Edge P.D.t P.D.h A S)
    (hq : P.F.valid (point P.D.t O 0) q) (held : G.params.holds O q)
    (front : Chain P.D.t P.D.h (m+1+1+m+1+1) S T) :
    ∃ i, P.Deployed m T (P.F.extend (point P.D.t O 0) (point P.D.t T 0) q) i := by
  obtain ⟨i,placed,_⟩ := P.obtain_cut G av early od dt hq held front
  exact ⟨i,placed⟩

end Job
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
