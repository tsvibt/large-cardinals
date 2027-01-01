module

public import Cardinals.Triples.RecordTests

/-!
# Reading a signed table before the source is admitted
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
namespace Layout
variable (M : Layout t k B H hb d h)

open Plan

def sees (i S a : V) :=
  Answer w (M.template (coord t S 0) (π₁ a)) i (query (t := t) S (π₂ a))

theorem sees_def (i : V) : ℒₒᵣ-relation (M.sees i) := by
  have := M.template_def
  have := LabelsPA.Filter.observes_def t
  have ar : ℒₒᵣ-relation[V] (fun S a => LabelsPA.Filter.observes t i S
      ⟪M.template (coord t S 0) (π₁ a),π₂ a⟫) := by
    apply DefinableRel₃.comp (P := LabelsPA.Filter.observes t)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := M.template)
      · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  unfold sees query
  simpa only [LabelsPA.Filter.observes,pi₁_pair,pi₂_pair] using ar

theorem pass_read (fields : M.Fields) {i : V} (sign : i = 2 ∨ i = 3)
    (ok : (M.dom.prod (Cell.pairs t k B H hb d h)).valid (point t S 0) a)
    (f : Action t (point t B H)) (dst : Column t (1+1) U)
    (xy : t.table.tie (f.fn (point t S 0)) (point t U 0))
    (rm : t.table.tie (f.fn (point t S 1)) (point t U 1))
    (sn : t.table.le (f.fn (point t S (1+1))) (point t U (1+1)))
    (yes : M.sees i S a) :
    M.sees i U ((M.dom.prod (Cell.pairs t k B H hb d h)).push f (point t S 0) (point t U 0) a) := by
  have live := live_of hb f xy.1 dst.start
  have eq := M.outside_iff fields ok.1 ok.2 f xy.1 dst.start
  simp only [sees,Answer,query,pi₂_pair,pair_unpair] at yes
  rw [prod_any]
  simp only [sees,pi₁_pair,pi₂_pair]
  rcases yes with ⟨out,tag⟩ | ⟨_,hit⟩
  · left
    simp only [query,pi₂_pair,pair_unpair]
    exact ⟨eq.mpr out,tag⟩
  have time : level w (zget (code w f.length f.code) (point t S 0)) (point t U 0) := by
    rw [eval_action f (point t S 0)]
    exact (t.rep.tied _ _).mpr xy
  have key : level w (zget (code w f.length f.code) (point t S 1)) (point t U 1) := by
    rw [eval_action f (point t S 1)]
    exact (t.rep.tied _ _).mpr rm
  have last : leq w (zget (code w f.length f.code) (point t S (1+1))) (point t U (1+1)) := by
    rw [eval_action f (point t S (1+1))]
    exact (t.rep.le _ _).mpr sn
  simp only [query,Cell.pairs,prod_any,pi₁_pair,pi₂_pair]
  exact fields.transport _ _ ok.1 _ _ live time i _ _ (π₁ (π₂ a)) (π₂ (π₂ a)) sign
    (by rw [pair_unpair]; exact hit)
    _ _ (point t U 1).property (point t U (1+1)).property
      (fun e => dst.visible (Subtype.ext e)) key last

def readTest (fields : M.Fields) {i : V} (sign : i = 2 ∨ i = 3) :
    RankTest (M.dom.prod (Cell.pairs t k B H hb d h)) (1+1) where
  holds := M.sees i
  defined := M.sees_def i
  image _ dst ok f send yes :=
    M.pass_read fields sign ok f dst (send _ zero_le) (send _ (lt_add_one _).le)
      (send _ le_rfl).1 yes
  grow := by
    intro S U a _ dst ok up yes
    apply M.pass_read fields sign ok (.unit t (point t B H)) dst _ _ _ yes
    · simpa using up.earlier 0 (_root_.zero_lt_one.trans (lt_add_one 1))
    · simpa using up.earlier 1 (lt_add_one _)
    simpa using up.last

end Layout
end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
