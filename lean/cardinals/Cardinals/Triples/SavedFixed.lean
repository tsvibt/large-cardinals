module

public import Cardinals.Triples.SavedImage

/-!
# Strict identity and composition at arbitrary height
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
namespace Wide

def Active (t : Valid false (graph w) (unit w) (carrier w)) (h : V) (x p : V) :=
  Ok t h x p ∧ x ≠ unit w

instance active_arith (t : Valid false (graph w) (unit w) (carrier w)) (h : V) :
    ℒₒᵣ-relation (Active t h) := by
  unfold Active
  apply Definable.and
  · exact ok_def t h
  apply Definable.not
  apply DefinableRel.comp (P := Eq) <;> infer_instance

theorem Active.peer (ok : Active t h x p) (hy : y ∈ carrier w) (eq : level w x y) :
    Active t h y p := by
  have r := ok.1.1
  have last : ¬leq w y (atPos t p h) :=
    fun ge => r.2.2.2.2 (before_trans t r.1 hy (point t (π₂ p) h).property eq.1 ge)
  refine ⟨⟨⟨hy,r.2.1,r.2.2.1,r.2.2.2.1,last⟩,ok.1.2⟩,?_⟩
  have small : (⟨x,r.1⟩ : Labels (carrier w)) ≠ t.table.e :=
    fun e => ok.2 (congrArg Subtype.val e)
  have vis := t.table.tie_ne_of_le ((t.rep.le ⟨y,hy⟩ ⟨x,r.1⟩).mp eq.2) small
  exact fun e => vis (Subtype.ext e)

include hb in
theorem fixed_at (hp : ReadyAt t h x p) (hf : f ∈ actions w)
    (hi : i ∈ carrier w) (above : ¬leq w i (atPos t p h)) (fix : Fixes w f i) :
    move t h f p = move t h (code w 0 0) p := by
  apply move_eq hp.2.1 _ hf hb
  have low (m : V) (hm : m ≤ h) : ¬leq w i (atPos t p m) :=
    fun bad => above (before_trans t hi (point t (π₂ p) m).property (point t (π₂ p) h).property
      bad ((t.rep.le (point t (π₂ p) m) (point t (π₂ p) h)).mpr (hp.col.mono hm le_rfl)))
  refine ⟨hp.2.1,fix _ hp.2.1.1 ?_,fun m hm => fix _ (point t (π₂ p) m).property (low m hm)⟩
  intro ge
  exact low 0 zero_le (before_trans t hi hp.2.1.1 (point t (π₂ p) 0).property ge
    ((t.rep.le ⟨π₁ p,hp.2.1.1⟩ (point t (π₂ p) 0)).mpr (t.table.le_of_lt hp.gap)))

include hb in
theorem still (hp : Ok t h x p) (live : Live w f x y) (back : leq w y x) : move t h f p = p := by
  let X : Labels (carrier w) := ⟨x,hp.1.1⟩
  let Y : Labels (carrier w) := ⟨y,live.2.1⟩
  obtain ⟨j,eq,le,vy⟩ := Plan.action (hb := hb) (X := X) (Y := Y) live
  have fix : Fixes w f x := by
    rw [eq]
    exact return_action j X Y le vy back
  exact (fixed_at (t := t) (i := x) (f := f) (hb := hb) hp.1 live.1 hp.1.1
    hp.1.2.2.2.2 fix).trans hp.2

include hb in
theorem compose (hp : Ok t h x p) (l : Live w f x y) (m : Live w g y z)
    (hc : c ∈ actions w) (comp : Composite w f g c) :
    move t h g (move t h f p) = move t h c p := by
  obtain ⟨moved,next⟩ := hp.1.push hb l
  obtain ⟨twice,valid⟩ := next.1.push hb m
  have once := target_comp hp.1.2.1 moved twice l.1 m.1 comp hb
  exact ((move_eq hp.1.2.1 once hc hb).trans valid.2).symm

end Wide
end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
