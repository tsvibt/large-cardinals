module

public import Cardinals.Triples.OnePairBackward

/-!
# Direct comparison at two cutoffs

Take the witness for the edge from O to the LAST column W. The
earlier chain survives. A different witness from O to the FIRST
column T, transported by the first witness, moves qualifications
from W to the image of T by extension. No denial binding a new
tuple is used in this comparison.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.OnePair
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H h l r O D U W X Y T B p u v z : V}
    {t : Valid q g e s} {b a x y : Labels s}
    {L K : Slots t (point t B H)} {R : Comparison K}
    {A N : RankTest (L.prod K) r}

/-- L is for the cutoff, K for the other parameters. The letter D
stands for the second anchor PO. Nothing here needs an image PT. -/
theorem cut_clash {params : RankTest L r} {good : RankTest K r}
    (rh : r < h) (base : Column t H B)
    (av : Available t H h B O) (start : Edge t h O T) (other : Edge t h D T)
    (P : Action t (point t B H)) (anchor : P.Sends r O D)
    (ba : t.table.lt (point t B H) a) (cut : t.table.le a (point t O 0))
    (fp : t.table.Fix P.fn a)
    (hp : L.valid (point t O 0) p) (hu : K.valid (point t T 0) u)
    (roll : Rollback R a (point t T 0) u)
    (up : Increasing R A) (down : Increasing R N)
    (no : ∀ ⦃X Z d z⦄, Available t H h B X → Chain t h l X Z →
      L.valid (point t X 0) d → params.holds X d →
      K.valid (point t X 0) z → good.holds X z →
      A.holds X ⟪d,z⟫ → N.holds X ⟪d,z⟫ → False)
    (qualified : params.holds T (L.push P (point t O 0) (point t T 0) p))
    (ok : good.holds T u)
    (yes : A.holds T ⟪L.extend (point t O 0) (point t T 0) p,u⟫)
    (opp : N.holds T ⟪L.push P (point t O 0) (point t T 0) p,u⟫)
    (path : Chain t h (l+1) T W) : False := by
  obtain ⟨E,front,last⟩ := path.unsnoc
  have high := lt_iff_succ_le.mp rh
  have far := start.trans path.edge
  obtain ⟨_,_,word,fix,loc,bound⟩ := far.at_pos (lt_add_one r) high
  let f : Action t (point t B H) := .of_fix word fix av.start
  have matchW : f.Sends r O W := loc
  have fx : t.table.Fix f.fn (point t O 0) := fix
  have vis : f.fn (point t E h) ≠ t.table.e :=
    t.table.tie_ne_of_le (t.table.le_trans
      (f.map.le (t.table.le_of_lt (last.sep le_rfl rh.le))) bound)
      (last.target.truncate high).visible
  obtain ⟨X,Z,short,first,_⟩ := front.image f.allowed.1 vis
  have move := f.sends_of_image first
  have live := move.live short.source
  have actX := (av.next start).image base f.allowed.1 f.fixed first live
  obtain ⟨Y,toY⟩ := other.source.exists_image f.allowed.1
  have edge := (other.image f.allowed.1 toY first live).truncate rh.le
  have atY := f.sends_of_image toY
  have yx := t.table.le_of_lt (edge.sep zero_le zero_le)
  have tx := (move 0 zero_le).1
  have vy := edge.source.start
  have vx := edge.target.start
  have vt := start.target.start
  have vw := path.target.start
  have tw := t.table.le_of_lt (path.edge.sep zero_le zero_le)
  have ot := t.table.le_of_lt (start.sep zero_le zero_le)
  have bw := (av.next start).start
  -- Q ▷ (witness O → T) carries qualification to X by extension.
  obtain ⟨_,_,a0,fix0,loc0,_⟩ := start.at_pos (lt_add_one r) high
  let f0 : Action t (point t B H) := .of_fix a0 fix0 av.start
  have matchT : f0.Sends r O T := loc0
  obtain ⟨j,fj,jlaw⟩ := lift_word f f0 av.start fix0
  have jx : j.Sends r W X := by
    intro k kr
    have eq := j.map.tie (t.table.tie_symm (matchW k kr))
    rw [jlaw] at eq
    exact t.table.tie_trans eq
      (t.table.tie_trans (f.map.tie (matchT k kr)) (move k (kr.trans rh.le)))
  have toW := K.extend_valid hu tw vw
  have goodW := good.pass path.edge rh.le bw hu ok
  have goodX := good.image (path.target.truncate rh.le) edge.target toW j jx goodW
  have jw := (jx 0 zero_le).1
  have wx := t.table.le_trans (j.grows _) jw
  have collapse : K.extend (point t W 0) (point t X 0)
      (K.extend (point t T 0) (point t W 0) u) =
      K.extend (point t T 0) (point t X 0) u :=
    K.extend_push (.unit t (point t B H)) hu (by simpa using tw) vw wx vx
  rw [K.push_fixed j toW (fj.mono (matchW 0 zero_le).2) jw vx,collapse] at goodX
  have common := K.extend_valid hu (t.table.le_trans tw wx) vx
  -- Q carries the sign at the second cutoff directly to X.
  obtain ⟨c,hc⟩ := P.compose f
  have pt := t.table.le_trans (anchor 0 zero_le).1
    (t.table.le_of_lt (other.sep zero_le zero_le))
  have cp : L.push f (point t T 0) (point t X 0)
      (L.push P (point t O 0) (point t T 0) p) =
      L.push c (point t O 0) (point t X 0) p :=
    L.compose P f c _ _ _ _ hc hp pt vt tx vx
  have second := L.push_valid P hp pt vt
  have valid := L.push_valid f second tx vx
  have paramX := params.image (start.target.truncate rh.le) edge.target second f
    (move.mono rh.le) qualified
  have neg := N.image (start.target.truncate rh.le) edge.target
    ((L.prod_valid K _ _ _).mpr ⟨second,hu⟩) f (move.mono rh.le) opp
  rw [L.prod_push,cp] at neg
  rw [cp] at valid paramX
  have negX := down edge.target valid (K.push_valid f hu tx vx) common
    (roll f _ (fx.mono cut) tx vx) neg
  -- Q ▷ P carries the first sign from W to Y, then across Y → X.
  obtain ⟨i,fi,ilaw⟩ := lift_word f P ba fp
  have iy : i.Sends r W Y := by
    intro k kr
    have eq := i.map.tie (t.table.tie_symm (matchW k kr))
    rw [ilaw] at eq
    exact t.table.tie_trans eq
      (t.table.tie_trans (f.map.tie (anchor k kr)) (atY k (kr.trans rh.le)))
  have iw := (iy 0 zero_le).1
  have it := t.table.le_trans (i.map.le tw) iw
  have toYp := t.table.le_trans (i.map.le (matchW 0 zero_le).1) iw
  have law (z) : i.fn (f.fn z) = c.fn z := by rw [hc]; exact ilaw z
  rw [law] at toYp
  have yesW := pass_sign A (path.edge.truncate rh.le) bw (L.extend_valid hp ot vt) hu yes
  have ow : L.extend (point t T 0) (point t W 0)
      (L.extend (point t O 0) (point t T 0) p) =
      L.extend (point t O 0) (point t W 0) p :=
    L.extend_push (.unit t (point t B H)) hp (by simpa using ot) vt tw vw
  rw [ow] at yesW
  have yesY := A.image (path.target.truncate rh.le) edge.source
    ((L.prod_valid K _ _ _).mpr ⟨L.extend_valid hp (t.table.le_trans ot tw) vw,toW⟩)
    i iy yesW
  rw [L.prod_push,old_parameters f i c law hp fx (matchW 0 zero_le).1 vw iw vy,
    K.push_extend i hu tw vw iw vy] at yesY
  have by0 := t.table.lt_of_lt_of_le av.start
    (t.table.le_trans (c.grows _) toYp)
  have yesX := pass_sign A edge by0 (L.push_valid c hp toYp vy)
    (K.push_valid i hu it vy) yesY
  rw [L.extend_push c hp toYp vy yx vx,K.extend_push i hu it vy yx vx] at yesX
  have ix := t.table.le_trans it yx
  have posX := up edge.target valid (K.push_valid i hu ix vx) common
    (roll i _ (fi.mono (f.grows a)) ix vx) yesX
  exact no actX short valid paramX common goodX posX negX

end Cardinals.Triples.Code.Internal.OnePair
end
