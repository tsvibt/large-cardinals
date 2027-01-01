module

public import Cardinals.Triples.SelectionLogic

/-!
# Assignment operations for an internal satisfaction relation

Both changes of environment are tested on atoms. Extension by a common
bound name preserves the relations, lifting the substitution vector under
each binder. Only the single-variable cases need to be supplied initially.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

structure Environments (A : Logic L M) where
  move : M → M → M → Prop
  moveDef : ℒₒᵣ-relation₃ move
  lift : ∀ {n e f x}, move n e f → A.ok n e → A.ok n f → A.name x →
    move (n+1) (A.push x e) (A.push x f)
  shifted : ∀ {n e f k r v}, move n e f → A.ok n e → A.ok n f →
    L.IsRel k r → IsSemitermVec L k n v →
      (A.sat f (shift L (qqRel k r v)) ↔ A.sat e (qqRel k r v))
  sub : M → M → M → M → M → Prop
  subDef : ℒₒᵣ-relation₅ sub
  underBinder : ∀ {n m w e f x}, sub n m w e f → A.ok n e → A.ok m f →
    IsSemitermVec L n m w → A.name x →
      sub (n+1) (m+1) (qVec L w) (A.push x e) (A.push x f)
  substituted : ∀ {n m w e f k r v}, sub n m w e f → A.ok n e → A.ok m f →
    IsSemitermVec L n m w → L.IsRel k r → IsSemitermVec L k n v →
      (A.sat f (subst L w (qqRel k r v)) ↔ A.sat e (qqRel k r v))
  drop : ∀ {e}, A.ok 0 e → ∃ f, A.ok 0 f ∧ move 0 f e
  fresh : ∀ {e x}, A.ok 0 e → A.name x →
    ∃ f, A.ok 0 f ∧ move 0 e f ∧ sub 1 0 ?[qqFvar 0] (A.push x f) f
  term : ∀ {e t}, A.ok 0 e → IsTerm L t →
    ∃ x, A.name x ∧ sub 1 0 ?[t] (A.push x e) e

end Cardinals.Triples.Selection
end
