module

public import Cardinals.Triples.RecordBounds

/-!
# Fixing above the top implies inclusion of both signed tables

Support is used on the image side. The strict boundary then
puts the very same pair in the old range.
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

theorem roll_tag (fields : M.Fields) (ok : M.src.ok x p) (l : Live w f x y)
    (fix : Fixes w f (coord t (M.head.spine p) 0)) {i : V} (tag : π₁ i = 2 ∨ π₁ i = 3)
    (hit : i ∈ data (M.template y (M.src.move f p))) :
    i ∈ data (M.template y (M.src.move (code w 0 0) p)) := by
  obtain ⟨j,r,s,u,v,rfl⟩ := decompose i
  rw [pi₁_pair] at tag
  obtain ⟨_,_,hu,hv,low⟩ := fields.support _ _ (M.laws.image ok l) _ _ _ _ _ tag hit
  obtain ⟨out,out',back⟩ := (M.returns fields).rollback x p ok _ _ l fix
  have pair : (Cell.pairs t k B H hb d h).valid y ⟪u,v⟫ :=
    (Slots.prod_valid _ _ _ _ _).mpr ⟨hu,hv⟩
  have old := mt (out _ pair).mpr low
  have dst := mt (out' _ pair).mp old
  have ans : Answer w (M.template y (M.src.move f p)) j ⟪r,s,u,v⟫ := by
    simp only [Answer,pi₂_pair]
    exact .inr ⟨low,hit⟩
  have next := back _ _ _ _ _ tag hu hv old ans
  simpa [Answer,dst] using next

theorem better (fields : M.Fields) (ok : M.src.ok x p) (rep : M.Represents x p a)
    (l : Live w f x y) {i : V} (hi : i ∈ carrier w) (large : ¬leq w i (π₁ a))
    (fix : Fixes w f i) : Better y (jump w f x y a) (jump w (code w 0 0) x y a) := by
  have src := M.there rep l
  have dst := M.there rep (live_unit t hb (M.legal ok).1 l)
  rw [(M.split (M.here rep)).1] at large
  obtain ⟨eq,metadata⟩ := fields.same_cell _ _ ok _ _ l i hi large fix
  have orig : Fixes w f (coord t (M.head.spine p) 0) := by
    intro u hu lt
    apply fix _ hu
    intro ge
    exact lt (before_trans t (point t (M.head.spine p) 0).property hi hu
      (before_trans t (point t (M.head.spine p) 0).property (M.legal ok).2 hi
        (M.first_le fields ok) ((t.2.2.1 _ hi _ (M.legal ok).2).2.resolve_left large)) ge)
  refine ⟨(M.split src).1.trans (eq.trans (M.split dst).1.symm),?_,?_⟩
  · intro j hj
    have high := (Syntax.lt2.trans Syntax.lt3).le.trans hj
    exact (M.unchanged src high).trans ((metadata j hj).trans (M.unchanged dst high).symm)
  intro j tag hit
  have big : 2 ≤ π₁ j := tag.elim (fun e => e.ge) (fun e => Syntax.lt2.le.trans e.ge)
  exact (M.unchanged dst big).mpr (M.roll_tag fields ok l orig tag ((M.unchanged src big).mp hit))

theorem top_move (fields : M.Fields) (ok : M.src.ok x p) (l : Live w f x y) :
    level w (π₁ (M.template y (M.src.move f p))) (zget f (π₁ (M.template x p))) := by
  let X : Labels (carrier w) := ⟨x,(M.legal ok).1⟩
  let Y : Labels (carrier w) := ⟨y,l.2.1⟩
  let A : Labels (carrier w) := ⟨π₁ (M.template x p),(M.legal ok).2⟩
  obtain ⟨j,rfl,le,live⟩ := action (hb := hb) (X := X) (Y := Y) l
  let q := M.dom.push j X Y p
  have good : M.src.ok y q := M.laws.image ok l
  let C : Labels (carrier w) := ⟨π₁ (M.template y q),(M.legal good).2⟩
  have first := (t.rep.tied A (point t (M.head.spine p) k)).mp (fields.last _ _ ok)
  have last := (t.rep.tied C (point t (M.head.spine q) k)).mp (fields.last _ _ good)
  have moved := M.head.move (x := X) (y := Y) (a := p) ok j le live k le_rfl
  change level w C (zget (code w j.length j.code) A)
  rw [eval_action j A]
  exact (t.rep.tied C (j.fn A)).mpr (t.table.tie_trans last
    (t.table.tie_symm (t.table.tie_trans (j.map.tie first) moved)))

theorem stable (fields : M.Fields) (ok : M.src.ok x p) (rep : M.Represents x p a) :
    Stable w x a := by
  intro f y l
  refine ⟨?_,fun _ hi => M.flags_move ok rep l hi,fun _ hi large => M.better fields ok rep l hi large⟩
  rw [(M.split (M.there rep l)).1,(M.split (M.here rep)).1]
  exact M.top_move fields ok l

end Plan
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
