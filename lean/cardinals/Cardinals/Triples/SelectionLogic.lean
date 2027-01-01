module

public import Cardinals.Triples.SelectedSigns
public import Cardinals.Triples.ProofLines

/-!
# Compositional readings of internal codes

Use arithmetic codes for environments. A well-formed environment at depth n
can read n bound variables and the free variables. The domain of binding is
the same in every environment. Finite assignments can be extended by defaults.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

structure Logic (L : Language) [L.Encodable] [L.LORDefinable]
    (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  ok : M → M → Prop
  sat : M → M → Prop
  name : M → Prop
  push : M → M → M
  okDef : ℒₒᵣ-relation ok
  satDef : ℒₒᵣ-relation sat
  extend : ∀ {n e x}, ok n e → name x → ok (n+1) (push x e)
  verum : ∀ {n e}, ok n e → sat e qqVerum
  falsum : ∀ {n e}, ok n e → ¬sat e qqFalsum
  atom : ∀ {n e k R v}, ok n e → L.IsRel k R → IsSemitermVec L k n v →
    (sat e (qqNRel k R v) ↔ ¬sat e (qqRel k R v))
  conj : ∀ {n e p q}, ok n e → IsSemiformula L n p → IsSemiformula L n q →
    (sat e (qqAnd p q) ↔ sat e p ∧ sat e q)
  disj : ∀ {n e p q}, ok n e → IsSemiformula L n p → IsSemiformula L n q →
    (sat e (qqOr p q) ↔ sat e p ∨ sat e q)
  univ : ∀ {n e p}, ok n e → IsSemiformula L (n+1) p →
    (sat e (qqAll p) ↔ ∀ x, name x → sat (push x e) p)
  ex : ∀ {n e p}, ok n e → IsSemiformula L (n+1) p →
    (sat e (qqExs p) ↔ ∃ x, name x ∧ sat (push x e) p)

theorem strong {P : M → Prop} (d : ℒₒᵣ-predicate P)
    (step : ∀ j, (∀ i < j, P i) → P j) (n : M) : P n := by
  suffices ∀ j, ∀ i < j, P i from this _ _ (lt_add_one n)
  refine Descent.induction ?_ (by simp) ?_
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
    apply DefinablePred.comp (P := P)
    infer_instance
  intro j ih i lt
  rcases (lt_succ_iff_le.mp lt).eq_or_lt with rfl | h
  · exact step _ ih
  exact ih i h

theorem sf_def (L : Language) [L.Encodable] [L.LORDefinable] :
    ℒₒᵣ-relation[M] (IsSemiformula L) :=
  FFL.FirstOrder.Defined.to_definable ⟨(IsSemiformula.defined (L := L) (V := M)).defined.2⟩

end Cardinals.Triples.Selection
end
