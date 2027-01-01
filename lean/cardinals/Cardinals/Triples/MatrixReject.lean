module

public import Cardinals.Triples.MatrixRead

/-!
# Rejecting at all images

The premise is one rank shorter than the rejection. A counterexample
must nevertheless move the entire column of the rejection, including
its last coordinate. The witness may be any internal word.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 1500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {p i j k S U r a : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {b : Labels (carrier (world p))} {L K : Slots t b}
    {A C : RankTest L r}


theorem moved_iff (f : Action t b) (c : Column t r S) (d : Column t r U) :
    Moved (world p) (code (world p) f.length f.code) r ⟪S,U⟫ ↔ f.Sends r S U := by
  simp only [Moved,pi₁_pair,pi₂_pair,Action.Sends]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [← c.val hx,← d.val hx,eval_action]
  exact t.rep.tied _ _

theorem Line.failure (h : Line p i L (r+1) 3) (hb : b.val = base (world p))
    (lt : src p i < i) (first : Reads p (src p i) A)
    (c : Column t (r+1) S) (ha : L.valid (point t S 0) a) :
    Bad p (prior p i) i ⟪S,a⟫ ↔ (Premises.unbound A).Failure S a := by
  have atImage (f : Action t b) {W : V} (d : Column t (r+1) W)
      (m : f.Sends (r+1) S W) :
      cell p (src p i) W (move (env p i) (code (world p) f.length f.code)
        ⟪zget S 0,zget W 0⟫ a) ∈ prior p i ↔
      A.holds W (L.push f (point t S 0) (point t W 0) a) := by
    have xy := (m 0 zero_le).1
    rw [← c.val zero_le,← d.val zero_le,h.frame.send _ _ _ _ ha xy d.start,
      earlier lt h.inside]
    exact first (d.truncate (lt_add_one r).le) (L.push_valid f ha xy d.start)
  simp only [Bad,h.depth,pi₁_pair,pi₂_pair]
  constructor
  · rintro ⟨u,hu,W,clean,m,hit⟩
    obtain ⟨f,rfl⟩ := (action_iff (t := t) hb).mp hu
    have d := (col_iff t).mp clean.1
    have moved := (moved_iff f c d).mp m
    exact ⟨f,W,0,d,moved,(atImage f d moved).mp hit⟩
  rintro ⟨f,W,_,d,m,hit⟩
  have moved : f.Sends (r+1) S (clip (world p) (r+1) W) := by
    intro x hx
    rw [point_clip d hx]
    exact m _ hx
  refine ⟨_,(action_iff (t := t) hb).mpr ⟨f,rfl⟩,_,clean_clip d,
    (moved_iff f c (clip_column d)).mpr moved,(atImage f (clip_column d) moved).mpr ?_⟩
  rw [point_clip d zero_le]
  refine A.agree (d.truncate (lt_add_one r).le) ((clip_column d).truncate (lt_add_one r).le)
      (L.push_valid f ha (m 0 zero_le).1 d.start) ?_ hit
  intro x hx
  rw [point_clip d (hx.trans (lt_add_one r).le)]
  exact t.table.tie_refl _

theorem Line.reject (h : Line p i L (r+1) 3) (hb : b.val = base (world p))
    (lt : src p i < i) (first : Reads p (src p i) A) : Reads p i A.K := by
  apply h.read
  intro S a _ c ha
  norm_num [step,h.opcode]
  exact not_congr (h.failure hb lt first c ha)

end Cardinals.Triples.Code.Internal.MatrixPA
end
