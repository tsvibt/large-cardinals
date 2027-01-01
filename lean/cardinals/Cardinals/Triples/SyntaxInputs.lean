module

public import Cardinals.Triples.SyntaxCombine

/-!
# The interface between one trial and syntax

All input data is local to environments, guards or atomic relations.
There are no supplied interpretations of compound formulas. The family
of scopes is a mathematical decoding of the numeric data. It need not
be definable in PA.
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

structure Inputs (b : V) (Z : V → Scope t B H (height b)) : Prop where
  program : Rows b p
  baseColumn : Column t H B
  basePoint : (point t B H).val = base (world p)
  room : Room b
  domain : ∀ n ≤ limit b, Frame (Z n).dom (frame b n)
  context : ∀ n ≤ limit b, Data (Z n).ctx (hold b n)
  relation : ∀ n k R v c, (ℒₛₑₜ).IsRel k R → IsSemitermVec ℒₛₑₜ k n v →
    (c = qqRel k R v ∨ c = qqNRel k R v) → Fit b c n →
    Atom b c n ⟪k,R,v⟫ (Z n)
  binder : ∀ n u c, IsSemiformula ℒₛₑₜ (n+1) u →
    (c = qqAll u ∨ c = qqExs u) → Fit b c n →
    Extension b c n (Z n) (Z (n+1))

theorem successor_code (sf : IsSemiformula ℒₛₑₜ n c) : ∃ z : V, c = z+1 := by
  rcases IsSemiformula.case_iff.mp sf with
    (⟨_,_,_,_,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩ | rfl | rfl |
     ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩) <;>
    exact ⟨_,rfl⟩

theorem Inputs.site (a : Inputs b Z) (fit : Fit b c n) (sf : IsSemiformula ℒₛₑₜ n c) :
    Site b c n (Z n) := by
  obtain ⟨z,rfl⟩ := successor_code sf
  exact ⟨a.basePoint,a.program.common fit.code fit.depth,a.domain n fit.depth,
    a.context n fit.depth,a.room.high fit.code⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
