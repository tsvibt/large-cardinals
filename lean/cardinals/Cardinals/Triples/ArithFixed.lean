module

public import Cardinals.Triples.ArithImage

/-!
# Actions fixing the record and its hidden boundary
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

def Active (t : Valid false (graph w) (unit w) (carrier w)) (x p : V) :=
  Ok t x p ∧ x ≠ unit w

instance active_arith (t : Valid false (graph w) (unit w) (carrier w)) :
    ℒₒᵣ-relation (Active t) := by
  unfold Active
  apply Definable.and
  · exact ok_def t
  apply Definable.not
  apply DefinableRel.comp (P := Eq) <;> infer_instance

theorem Active.peer (ok : Active t x p) (hy : y ∈ carrier w) (eq : level w x y) :
    Active t y p := by
  have r := ok.1.1
  have last : ¬leq w y (atPos t p 5) :=
    fun ge => r.2.2.2.2 (before_trans t r.1 hy (point t (π₂ p) 5).property eq.1 ge)
  refine ⟨⟨⟨hy,r.2.1,r.2.2.1,r.2.2.2.1,last⟩,ok.1.2⟩,?_⟩
  have small : (⟨x,r.1⟩ : Labels (carrier w)) ≠ t.table.e :=
    fun e => ok.2 (congrArg Subtype.val e)
  have vis := t.table.tie_ne_of_le ((t.rep.le ⟨y,hy⟩ ⟨x,r.1⟩).mp eq.2) small
  exact fun e => vis (Subtype.ext e)

include hb in
theorem fixed_at (hp : ReadyAt t x p) (hf : f ∈ actions w)
    (hi : i ∈ carrier w) (above : ¬leq w i (atPos t p 5)) (fix : Fixes w f i) :
    move t f p = move t (code w 0 0) p := by
  apply move_eq hp.2.1 _ hf hb
  have low (m : V) (hm : m ≤ 5) : ¬leq w i (atPos t p m) :=
    fun bad => above (before_trans t hi (point t (π₂ p) m).property (point t (π₂ p) 5).property
      bad ((t.rep.le (point t (π₂ p) m) (point t (π₂ p) 5)).mpr (hp.col.mono hm le_rfl)))
  refine ⟨hp.2.1,fix _ hp.2.1.1 ?_,fun m hm => fix _ (point t (π₂ p) m).property (low m hm)⟩
  intro ge
  exact low 0 zero_le (before_trans t hi hp.2.1.1 (point t (π₂ p) 0).property ge
    ((t.rep.le ⟨π₁ p,hp.2.1.1⟩ (point t (π₂ p) 0)).mpr (t.table.le_of_lt hp.gap)))

/-- A word which does not raise a visible level has no letter below it. -/
theorem return_fix {s g e u n : V} (d : Valid false g e s)
    (v : ValidWord s u n) (X : Labels s) (vis : X ≠ d.table.e)
    (back : d.table.le (act d v X) X) : d.table.Fix (act d v) X := by
  apply act_fix d v
  intro i hi
  let z : Labels s := ⟨zget u i,v i hi⟩
  apply (d.rep.le X z).mpr
  by_contra low
  have less : d.table.lt z X := low
  have strict := d.table.raise (d.table.le_of_lt less) vis
  exact strict (d.table.le_trans (letter_le d v X hi) back)

theorem return_action {L : Labels (carrier w)} (j : Action t L) (X Y : Labels (carrier w))
    (le : t.table.le (j.fn X) Y) (vis : Y ≠ t.table.e) (back : leq w Y X) :
    Fixes w (code w j.length j.code) X := by
  have small : X ≠ t.table.e := t.table.tie_ne_of_le (t.table.le_trans (j.grows X) le) vis
  have bound : t.table.le (j.fn X) X := t.table.le_trans le ((t.rep.le Y X).mp back)
  exact fixes_of j (x := X) (return_fix t j.allowed.1 X small bound)

include hb in
theorem still (hp : Ok t x p) (live : Live w f x y) (back : leq w y x) : move t f p = p := by
  let X : Labels (carrier w) := ⟨x,hp.1.1⟩
  let Y : Labels (carrier w) := ⟨y,live.2.1⟩
  obtain ⟨j,eq,le,vy⟩ := Plan.action (hb := hb) (X := X) (Y := Y) live
  have fix : Fixes w f x := by
    rw [eq]
    exact return_action j X Y le vy back
  exact (fixed_at (t := t) (i := x) (f := f) (hb := hb) hp.1 live.1 hp.1.1
    hp.1.2.2.2.2 fix).trans hp.2

include hb in
theorem compose (hp : Ok t x p) (l : Live w f x y) (m : Live w g y z)
    (hc : c ∈ actions w) (comp : Composite w f g c) :
    move t g (move t f p) = move t c p := by
  obtain ⟨moved,next⟩ := hp.1.push hb l
  obtain ⟨twice,valid⟩ := next.1.push hb m
  have once := target_comp hp.1.2.1 moved twice l.1 m.1 comp hb
  exact ((move_eq hp.1.2.1 once hc hb).trans valid.2).symm

end ArithmeticRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
