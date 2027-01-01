module

public import Cardinals.Triples.OnePairReading

/-!
# From a guarded sign to a reading

The exclusion needed is the ordinary incompatibility of the two
guarded signs at the SAME low-qualified pair. A witness for the
opposite sign need not descend twice in the input preorder.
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

/-- Image of a sign with a parameter already extended from the
saved source. -/
theorem move_sign (A : RankTest (L.prod K) r)
    (src : Column t r T) (dst : Column t r X)
    (f : Action t b) (sent : f.Sends r T X)
    (hp : L.valid (point t O 0) p)
    (le : t.table.le (point t O 0) (point t T 0))
    (hu : K.valid (point t T 0) u)
    (yes : A.holds T ⟪L.extend (point t O 0) (point t T 0) p,u⟫) :
    A.holds X ⟪L.push f (point t O 0) (point t X 0) p,
      K.push f (point t T 0) (point t X 0) u⟫ := by
  have mv := A.image src dst ((L.prod_valid K _ _ _).mpr
    ⟨L.extend_valid hp le src.start,hu⟩) f sent yes
  rwa [L.prod_push, L.push_extend f hp le src.start (sent 0 zero_le).1 dst.start] at mv

/-- Extend the two components of a sign to the end of an edge. -/
theorem pass_sign (A : RankTest (L.prod K) r)
    (step : Edge t r T X) (base : t.table.lt b (point t T 0))
    (hp : L.valid (point t T 0) p) (hu : K.valid (point t T 0) u)
    (yes : A.holds T ⟪p,u⟫) :
    A.holds X ⟪L.extend (point t T 0) (point t X 0) p,
      K.extend (point t T 0) (point t X 0) u⟫ := by
  have v := A.pass step le_rfl base ((L.prod_valid K _ _ _).mpr ⟨hp,hu⟩) yes
  rwa [L.prod_extend] at v

/-- Send the input under w and then j. It is below the argument
extended to the query and then acted on by j. -/
theorem compare_after (hu : K.valid x u) (roll : Rollback R a x u)
    (w j c : Action t b) (fw : t.table.Fix w.fn a) (eq : c.fn = j.fn ∘ w.fn)
    (reach : t.table.le (c.fn x) y) (vy : y ≠ t.table.e) :
    R.rel y (K.push c x y u) (K.push j x y u) := by
  have mid : t.table.le (j.fn (w.fn x)) y := by rw [eq] at reach; exact reach
  have vis := t.table.tie_ne_of_le (t.table.le_trans (j.grows _) mid) vy
  have le := t.table.le_refl (w.fn x)
  have h := R.move j _ y _ _ (K.push_valid w hu le vis)
    (K.extend_valid hu (w.grows x) vis) (roll w _ fw le vis) mid vy
  have comp : K.push j (w.fn x) y (K.push w x (w.fn x) u) = K.push c x y u :=
    K.compose w j c _ _ _ _ eq hu le vis mid vy
  rwa [comp,K.push_extend j hu (w.grows x) vis mid vy] at h

section Forward

variable {L K : Slots t (point t B H)} {R : Comparison K} {low : RankTest K 1}
    {A N : RankTest (L.prod K) r}

/-- No assumption on the length l other than the given common
incompatibility bound. Availability is preserved in the actual image. -/
def Excludes (params : RankTest L r) (low : RankTest K 1) (A N : RankTest (L.prod K) r) (h l : V) : Prop :=
  ∀ ⦃U W p z⦄, Available t H h B U → Chain t h l U W →
    L.valid (point t U 0) p → params.holds U p → K.valid (point t U 0) z → low.holds U z →
    A.holds U ⟪p,z⟫ → N.holds U ⟪p,z⟫ → False

theorem forward {params : RankTest L r} (ir : 1+1 ≤ r) (rh : r ≤ h) (base : Column t H B)
    (av : Available t H h B O) (old : Edge t h O D) (into : Edge t h D T)
    (cut : t.table.le a (point t O 0))
    (hp : L.valid (point t O 0) p) (hu : K.valid (point t T 0) u)
    (roll : Rollback R a (point t T 0) u)
    (tr : TransitiveAt R) (inc : Increasing R A) (no : Excludes params low A N h l)
    (qualified : params.holds T (L.extend (point t O 0) (point t T 0) p))
    (yes : A.holds T ⟪L.extend (point t O 0) (point t T 0) p,u⟫)
    (path : Chain t h (l+1) T W) :
    Read R low N a O D p W (K.extend (point t T 0) (point t W 0) u) := by
  obtain ⟨E,front,last⟩ := path.unsnoc
  have far := (old.trans into).trans path.edge
  have two := ir.trans rh
  have one : (1 : V) ≤ r := le_self_add.trans ir
  obtain ⟨_,_,v,fix,loc,cap⟩ := far.at_pos (lt_add_one 1) two
  let w : Action t (point t B H) := .of_fix v fix av.start
  have fw : t.table.Fix w.fn a := fix.mono cut
  have top : t.table.le (w.fn (point t W 0)) (point t W (1+1)) :=
    t.table.le_trans (w.map.le (last.target.mono zero_le (one.trans rh))) cap
  have vis := t.table.tie_ne_of_le top (last.target.truncate two).visible
  have endCap := t.table.lt_of_lt_of_le (w.map.strict last.gap vis) top
  have beforeE := (front.next into).sep rh le_rfl
  have bound := t.table.lt_of_le_of_lt (w.map.le (t.table.le_of_lt beforeE)) endCap
  refine ⟨w,fw,loc,bound,?_⟩
  intro j c eq live X col sent reach z hz good vz bad
  have whole : c.fn (point t E h) ≠ t.table.e := by
    rw [eq]
    exact t.table.ne_of_lt (j.map.strict endCap live)
  obtain ⟨Y,Z,short,first,_⟩ := front.image c.allowed.1 whole
  have moves := c.sends_of_image first
  have liveT := moves.live short.source
  have avT := (av.next old).next into
  have active := avT.image base c.allowed.1 c.fixed first liveT
  obtain ⟨D',d⟩ := into.source.exists_image c.allowed.1
  have step := (into.image c.allowed.1 d first liveT).truncate rh
  have xy := step.change_source col (fun k kr =>
    t.table.tie_trans (t.table.tie_symm ((c.sends_of_image d) k (kr.trans rh))) (sent k kr))
  have bx := t.table.lt_of_lt_of_le (av.next old).start
    (t.table.le_trans (c.grows _) (sent 0 zero_le).1)
  have le := t.table.le_of_lt (xy.sep zero_le zero_le)
  have py := t.table.le_trans
    (c.map.le (t.table.le_of_lt (old.sep zero_le zero_le))) (sent 0 zero_le).1
  have nz := pass_sign N xy bx (L.push_valid c hp py col.start) hz bad
  rw [L.extend_push c hp py col.start le xy.target.start] at nz
  have lowY := low.pass xy one bx hz good
  have harg := K.extend_valid hu (t.table.le_of_lt (path.edge.sep zero_le zero_le))
    path.target.start
  have rel := R.move (.unit t (point t B H)) (point t X 0) (point t Y 0) _ _
    (K.push_valid j harg reach col.start) hz vz (by simpa using le) xy.target.start
  change R.rel (point t Y 0)
    (K.extend (point t X 0) (point t Y 0) (K.push j (point t W 0) (point t X 0)
      (K.extend (point t T 0) (point t W 0) u)))
    (K.extend (point t X 0) (point t Y 0) z) at rel
  have tw := t.table.le_of_lt (path.edge.sep zero_le zero_le)
  rw [K.push_extend j hu tw path.target.start reach col.start,
    K.extend_push j hu (t.table.le_trans (j.map.le tw) reach) col.start le xy.target.start] at rel
  have ty := (moves 0 zero_le).1
  have left := compare_after hu roll w j c fw eq ty xy.target.start
  have valid := K.push_valid c hu ty xy.target.start
  have larger := K.extend_valid hz le xy.target.start
  have together := tr _ _ _ _ valid
    (K.push_valid j hu (t.table.le_trans (j.map.le tw)
      (t.table.le_trans reach le)) xy.target.start) larger left rel
  have moved := move_sign A (into.target.truncate rh) xy.target c (moves.mono rh) hp
    (t.table.le_of_lt ((old.trans into).sep zero_le zero_le)) hu yes
  have pv := L.push_valid c hp (t.table.le_trans py le) xy.target.start
  have ot := t.table.le_of_lt ((old.trans into).sep zero_le zero_le)
  have oldQ := params.image (into.target.truncate rh) xy.target
    (L.extend_valid hp ot into.target.start) c (moves.mono rh) qualified
  rw [L.push_extend c hp ot into.target.start ty xy.target.start] at oldQ
  exact no active short pv oldQ larger lowY (inc xy.target pv valid larger together moved) nz

end Forward

end Cardinals.Triples.Code.Internal.OnePair
end
