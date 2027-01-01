module

public import Cardinals.Triples.SyntaxCorrect

/-!
# End-to-end arithmetic readout

A query is ⟪code,depth,column,assignment⟫. At a sufficiently long
available chain the two answers cannot both hold and neither can their
two rejections. No local derivation or directory is supplied here.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Syntax
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2200000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Signs
variable {p b n c z u v i j k r x a d e B H h : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {L K : Slots t (point t B H)}
variable {Z : V → Scope t B H (height b)}
open scoped Cardinals.Triples.Reflection
variable {S a' W : V}

def bitAt (b k v : V) :=
  test (compile b) (addr b (π₁ v) (π₁ (π₂ v)) k)
    (π₁ (π₂ (π₂ v))) (π₂ (π₂ (π₂ v)))

instance bitAt_def : ℒₒᵣ-relation₃[V] bitAt := by
  unfold bitAt
  apply DefinableRel₄.comp (P := test)
  · apply DefinableFunction₁.comp (F := compile); infer_instance
  · apply DefinableFunction₄.comp (F := addr)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

theorem Inputs.excludes (a : Inputs b Z) (fit : Fit b c n) (sf : IsSemiformula ℒₛₑₜ n c)
    (active : Available t H (height b) B S) (path : Chain t (height b) (charge (allow b c)) S W)
    (valid : (Z n).dom.valid (point t S 0) a') (held : (Z n).ctx.holds S a') :
    (¬(test p (addr b c n 11) S a' ∧ test p (addr b c n 12) S a')) ∧
    (¬(test p (addr b c n 13) S a' ∧ test p (addr b c n 14) S a')) := by
  obtain ⟨cost,ctx,pos,neg,kp,kn⟩ := listed b c n
  have site := a.site fit sf
  have old := (site.common.ctx.load site.fr site.ctx).stored site.fr
  have r := a.clear fit sf
  unfold Clear at r
  rw [cost,ctx,pos,neg,kp,kn] at r
  exact r S W a' active path ((valid_iff old.frame path.source).mpr valid)
    ((old.reads path.source valid).mpr held)

theorem compiled_exclusions
    {t : Valid false (graph (world (compile b))) (unit (world (compile b)))
      (carrier (world (compile b)))}
    {Z : V → Scope t B H (height b)}
    (a : Inputs b Z) (fit : Fit b c n) (sf : IsSemiformula ℒₛₑₜ n c)
    (active : Available t H (height b) B S) (path : Chain t (height b) (charge (allow b c)) S W)
    (valid : (Z n).dom.valid (point t S 0) a') (held : (Z n).ctx.holds S a') :
    (¬(bitAt b 11 ⟪c,n,S,a'⟫ ∧ bitAt b 12 ⟪c,n,S,a'⟫)) ∧
    (¬(bitAt b 13 ⟪c,n,S,a'⟫ ∧ bitAt b 14 ⟪c,n,S,a'⟫)) := by
  simp only [bitAt,pi₁_pair,pi₂_pair]
  exact a.excludes fit sf active path valid held

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
