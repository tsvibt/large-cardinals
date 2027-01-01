module

public import Cardinals.Triples.OnePairForward

/-!
# A reading rules out the opposite sign immediately

Only the saved edge through r has to survive. The action carrying
the full sign and the action carrying low qualification agree just
through position one. The witness is the unshifted extended input.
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
    {L K : Slots t b} {R : Comparison K} {low : RankTest K 1}
    {A N : RankTest (L.prod K) r}

/-- If i ∘ f = c and f only extends the old data, the result
of moving the extended parameters by i is exactly c's result. -/
theorem old_parameters (f i c : Action t b) (law : ∀ z, i.fn (f.fn z) = c.fn z)
    (hp : L.valid x p) (fix : t.table.Fix f.fn x)
    (fy : t.table.le (f.fn x) y) (vy : y ≠ t.table.e)
    {d : Labels s} (id' : t.table.le (i.fn y) d) (vd : d ≠ t.table.e) :
    L.push i y d (L.extend x y p) = L.push c x d p := by
  rw [← L.push_fixed f hp fix fy vy]
  exact L.compose f i c _ _ _ _ (funext fun z => (law z).symm) hp fy vy id' vd

theorem backward (ir : 1+1 ≤ r) (rh : r < h)
    (old : Edge t h O D) (into : Edge t h D T)
    (ba : t.table.lt b a) (cut : t.table.le a (point t O 0))
    (hp : L.valid (point t O 0) p) (hu : K.valid (point t T 0) u)
    (roll : Rollback R a (point t T 0) u) (inc : Increasing R N)
    (good : low.holds T u)
    (opp : N.holds T ⟪L.extend (point t O 0) (point t T 0) p,u⟫) :
    ¬Read R low N a O D p T u := by
  rintro ⟨w,fw,loc,cap,deny⟩
  have far := old.trans into
  have bo := t.table.lt_of_lt_of_le ba cut
  have one : (1 : V) ≤ r := le_self_add.trans ir
  have high := lt_iff_succ_le.mp rh
  obtain ⟨_,_,word,fix,qs,last⟩ := far.at_pos (lt_add_one r) high
  let f : Action t b := .of_fix word fix bo
  have fq : f.Sends r O T := qs
  have fx : t.table.Fix f.fn (point t O 0) := fix
  have vis : f.fn (point t T (1+1)) ≠ t.table.e :=
    t.table.tie_ne_of_le (t.table.le_trans
      (f.map.le (into.target.mono ir rh.le)) last) (into.target.truncate high).visible
  obtain ⟨i,fi,iw⟩ := lift_word f w ba fw
  obtain ⟨j,fj,jf⟩ := lift_word f f bo fx
  obtain ⟨c,hc⟩ := w.compose f
  have live : c.fn (point t D r) ≠ t.table.e := by
    rw [hc]
    exact t.table.ne_of_lt (f.map.strict cap vis)
  have old' := old.truncate rh.le
  obtain ⟨Y,cy⟩ := old'.source.exists_image c.allowed.1
  obtain ⟨X,cx⟩ := old'.target.exists_image c.allowed.1
  have edge := old'.image c.allowed.1 cy cx live
  have sy := c.sends_of_image cy
  have sx := c.sends_of_image cx
  have law (z) : i.fn (f.fn z) = c.fn z := by rw [hc]; exact iw z
  have by0 := t.table.lt_of_lt_of_le bo
    (t.table.le_trans (c.grows _) (sy 0 zero_le).1)
  have im : i.Sends r T Y := by
    intro k kr
    have tied := i.map.tie (t.table.tie_symm (fq k kr))
    rw [law] at tied
    exact t.table.tie_trans tied (sy k kr)
  have fm : f.Sends 1 T Y := by
    intro k k1
    have tied := f.map.tie (t.table.tie_symm (loc k k1))
    have e := sy k (k1.trans one)
    rw [hc] at e
    exact t.table.tie_trans tied e
  have jm : j.Sends 1 T Y := by
    intro k k1
    have tied := j.map.tie (t.table.tie_symm (fq k (k1.trans one)))
    rw [jf] at tied
    exact t.table.tie_trans tied
      (t.table.tie_trans (f.map.tie (fq k (k1.trans one))) (fm k k1))
  have yx := t.table.le_of_lt (edge.sep zero_le zero_le)
  have vy := edge.source.start
  have vx := edge.target.start
  have iy := (im 0 zero_le).1
  have jy := (jm 0 zero_le).1
  have fy := (fm 0 zero_le).1
  have ty := t.table.le_trans (j.grows _) jy
  have tx := t.table.le_trans ty yx
  have jfix := fj.mono (fq 0 zero_le).2
  have lowY := low.image (into.target.truncate (one.trans rh.le))
    (edge.source.truncate one) hu j jm good
  rw [K.push_fixed j hu jfix jy vy] at lowY
  have lowX := low.pass edge one by0 (K.extend_valid hu ty vy) lowY
  have twice : K.extend (point t Y 0) (point t X 0)
      (K.extend (point t T 0) (point t Y 0) u) =
      K.extend (point t T 0) (point t X 0) u :=
    K.extend_push (.unit t b) hu (by simpa using ty) vy yx vx
  rw [twice] at lowX
  have ot := t.table.le_of_lt (far.sep zero_le zero_le)
  have moved := N.image (into.target.truncate rh.le) edge.source
    ((L.prod_valid K _ _ _).mpr ⟨L.extend_valid hp ot into.target.start,hu⟩) i im opp
  rw [L.prod_push,old_parameters f i c law hp fx (fq 0 zero_le).1 into.target.start
    iy vy] at moved
  have pv := L.push_valid c hp (sy 0 zero_le).1 vy
  have movedX := pass_sign N edge by0 pv (K.push_valid i hu iy vy) moved
  rw [L.extend_push c hp (sy 0 zero_le).1 vy yx vx,
      K.extend_push i hu iy vy yx vx] at movedX
  have ff := fx.mono cut
  have ifix := fi.mono (f.grows a)
  have ix := t.table.le_trans iy yx
  have fx' := t.table.le_trans fy yx
  have valid := K.extend_valid hu tx vx
  have larger := inc edge.target (L.push_valid c hp (t.table.le_trans
    (sy 0 zero_le).1 yx) vx) (K.push_valid i hu ix vx) valid
      (roll i _ ifix ix vx) movedX
  exact deny f c hc vis X edge.target sx fx' _ valid lowX (roll f _ ff fx' vx) larger

end Cardinals.Triples.Code.Internal.OnePair
end
