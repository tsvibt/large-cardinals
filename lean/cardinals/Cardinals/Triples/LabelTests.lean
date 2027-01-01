module

public import Cardinals.Triples.LabelAnswers

/-!
# Both signed readings are rank-two tests

The same transfer proof covers exact images and raising the last
coordinate. For an out-of-range input, only the default answer is
used and the input labels need not be in the earlier table.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


namespace Filter

variable (d : Filter V)
variable {w a u v i S U : V} (t : Valid false (graph w) (unit w) (carrier w))
    {b x y r s m n : Labels (carrier w)} (hb : b.val = base w)


theorem transfer (sign : i = 2 ∨ i = 3)
    (ha : (d.signed.labels t hb).valid x a) (hu : (d.signed.labels t hb).valid x u) (hv : (d.signed.labels t hb).valid x v)
    (f : Action t b) (xy : t.table.tie (f.fn x) y) (vy : y ≠ t.table.e)
    (rm : t.table.tie (f.fn r) m) (sn : t.table.le (f.fn s) n) (vn : n ≠ t.table.e)
    (h : Answer w a i ⟪r.val,s.val,u,v⟫) :
    Answer w ((d.signed.labels t hb).push f x y a) i ⟪m.val,n.val,(d.signed.labels t hb).push f x y u,(d.signed.labels t hb).push f x y v⟫ := by
  have live := live_of hb f xy.1 vy
  simp only [Answer,pi₂_pair] at h
  rcases h with ⟨out,eq⟩ | ⟨low,bit⟩
  · left
    refine ⟨?_,eq⟩
    simp only [Outside,pi₁_pair,pi₂_pair] at out ⊢
    exact out.imp (d.not_lower t hb ha hu f xy.1 vy) (d.not_lower t hb ha hv f xy.1 vy)
  have zero : level w (zget (code w f.length f.code) x) y := by
    rw [eval_action f x]
    exact (t.rep.tied _ _).mpr xy
  refine ((d.coherent t ha).2 _ _ live).2 zero _ _ _ _ _ sign low bit _ _
    m.property n.property (fun e => vn (Subtype.ext e)) ?_ ?_
  · rw [eval_action f r]
    exact (t.rep.tied _ _).mpr rm
  rw [eval_action f s]
  exact (t.rep.le _ _).mpr sn

def observes (i S a : V) :=
  Answer w (π₁ a) i ⟪coord t S 1,coord t S (1+1),π₁ (π₂ a),π₂ (π₂ a)⟫

theorem observes_def : ℒₒᵣ-relation₃ (observes t) := by
  unfold observes
  apply DefinableRel₄.comp (P := Answer)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₂.comp (F := coord t)
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

set_option maxHeartbeats 800000 in
def reading (sign : i = 2 ∨ i = 3) : RankTest ((d.signed.labels t hb).prod ((d.signed.labels t hb).prod (d.signed.labels t hb))) (1+1) where
  holds := observes t i
  defined := by
    have := observes_def t
    apply DefinableRel₃.comp (P := observes t) <;> infer_instance
  image _ dst h f send q := by
    have key := send 1 (lt_add_one _).le
    have endpt := (send _ le_rfl).1
    simpa only [observes,coord,Slots.push,Slots.prod,pi₁_pair,pi₂_pair] using
      d.transfer t hb sign h.1 h.2.1 h.2.2 f (send _ zero_le) dst.start key endpt dst.visible q
  grow := by
    intro S U a _ dst h up q
    have key := up.earlier 1 (lt_add_one _)
    have xy := up.earlier 0 (_root_.zero_lt_one.trans (lt_add_one 1))
    let f := Action.unit t b
    have step := d.transfer t hb sign h.1 h.2.1 h.2.2 f
      (x := point t S 0) (r := point t S 1) (s := point t S (1+1))
      (y := point t U 0) (m := point t U 1) (n := point t U (1+1))
      (by simpa [f] using xy) dst.start (by simpa [f] using key)
      (by simpa [f] using up.last) dst.visible q
    simpa only [observes,coord,Slots.extend,Slots.push,Slots.prod,pi₁_pair,pi₂_pair,f] using step

end Filter

end Cardinals.Triples.Code.Internal.LabelsPA
end
