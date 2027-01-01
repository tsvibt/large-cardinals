module

public import Cardinals.Triples.LabelSource

/-!
# Visible transitions between times

These calculations are independent of the source and of which
additional checks the enumeration makes.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


variable {w x y z a f g k : V} (t : Valid false (graph w) (unit w) (carrier w))
    {b : Labels (carrier w)} (hb : b.val = base w)

include t in
theorem before_trans (hx : x ∈ carrier w) (hy : y ∈ carrier w) (hz : z ∈ carrier w)
    (l : leq w x y) (m : leq w y z) : leq w x z := (t.2.2.2 _ hx _ hy _ hz).2 l m

include t hb

theorem live_le (hx : x ∈ carrier w) (l : Live w f x y) : leq w x y := by
  obtain ⟨i,rfl⟩ := (action_iff (t := t) hb).mp l.1
  let X : Labels (carrier w) := ⟨x,hx⟩
  have reach : leq w (zget (code w i.length i.code) X) y := l.2.2.2
  rw [eval_action i X] at reach
  exact before_trans t hx (i.fn X).property l.2.1
    ((t.rep.le X (i.fn X)).mpr (i.grows X)) reach

theorem live_unit (hx : x ∈ carrier w) (l : Live w f x y) :
    Live w (code w 0 0) x y := by
  apply live_of (t := t) hb (.unit t b) (x := ⟨x,hx⟩) (y := ⟨y,l.2.1⟩)
  · rw [Action.unit_apply]
    exact (t.rep.le ⟨x,hx⟩ ⟨y,l.2.1⟩).mp (live_le t hb hx l)
  exact fun e => l.2.2.1 (congrArg Subtype.val e)

theorem live_shift (hx : x ∈ carrier w) (hy : y ∈ carrier w)
    (xy : leq w x y) (l : Live w f y z) : Live w f x z := by
  obtain ⟨i,rfl⟩ := (action_iff (t := t) hb).mp l.1
  let X : Labels (carrier w) := ⟨x,hx⟩
  let Y : Labels (carrier w) := ⟨y,hy⟩
  have reach : leq w (zget (code w i.length i.code) Y) z := l.2.2.2
  rw [eval_action i Y] at reach
  refine ⟨l.1,l.2.1,l.2.2.1,?_⟩
  change leq w (zget (code w i.length i.code) X) z
  rw [eval_action i X]
  exact before_trans t (i.fn X).property (i.fn Y).property l.2.1
    ((t.rep.le (i.fn X) (i.fn Y)).mpr (i.map.le ((t.rep.le X Y).mp xy))) reach

theorem comp_live (hx : x ∈ carrier w) (l : Live w f x y) (m : Live w g y z)
    (hk : k ∈ actions w) (comp : Composite w f g k) : Live w k x z := by
  obtain ⟨c,lc,pc⟩ := live_comp t hb hx l m
  refine ⟨hk,m.2.1,m.2.2.1,?_⟩
  rw [comp x hx,← pc x hx]
  exact lc.2.2.2

end Cardinals.Triples.Code.Internal.LabelsPA
end
