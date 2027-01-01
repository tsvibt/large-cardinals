module

public import Cardinals.Triples.RowNumbers

/-!
# A total bounded witness request

A successful search asks for a witness below b. On failure, the
bound itself is a valid output, even at b = 0. The only varying
formula code is evaluated with bounded satisfaction in the trial.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

namespace Bounded
open Code Code.Internal

def signed (pos : Bool) (p : Prop) : Prop := if pos then p else ¬p

def hit (pos : Bool) (c e i : M) : Prop := signed pos (BoundedSatisfied (i ∷ e) c)

/-- No demand that a tuple code, as opposed to its entries, be present. -/
def pick (pos : Bool) (c b e i : M) : Prop :=
  i ≤ b ∧ ((∃ j < b, hit pos c e j) → i < b ∧ hit pos c e i)

theorem hit_def (pos : Bool) : ℒₒᵣ-relation₃[M] (hit pos) := by
  have : ℒₒᵣ-relation[M] BoundedSatisfied :=
    FFL.FirstOrder.Defined.to_definable ⟨(BoundedSatisfied.defined (V := M)).defined.2⟩
  have : ℒₒᵣ-function₂[M] adjoin :=
    FFL.FirstOrder.Defined.to_definable ⟨adjoin_defined.df⟩
  unfold hit signed
  cases pos <;> simp only [Bool.false_eq_true,↓reduceIte] <;> definability

theorem pick_def (pos : Bool) : ℒₒᵣ-relation₄[M] (pick pos) := by
  have := hit_def (M := M) pos
  unfold pick
  definability

theorem exists_pick (pos : Bool) (c b e : M) : ∃ i, pick pos c b e i := by
  by_cases ok : ∃ j < b, hit pos c e j
  · obtain ⟨i,h,t⟩ := ok
    exact ⟨i,h.le,fun _ => ⟨h,t⟩⟩
  exact ⟨b,le_rfl,fun h => (ok h).elim⟩

theorem hit_iff (pos : Bool) {n : ℕ} {φ : ArithmeticSemisentence (n+1)}
    (hφ : ℬ[<, ℒₒᵣ].Closure φ) (v : Fin n → M) (i : M) :
    hit pos ⌜φ⌝ (matrixToVec v) i ↔ signed pos (M ⊧/(i :> v) φ) := by
  have eq : matrixToVec (i :> v) = i ∷ matrixToVec v := rfl
  rw [hit,← eq,boundedSatisfied_quote_iff hφ]

variable {q : Bool} {g a m H B : M} {t : Valid q g a m}
    {x : Labels m} {b : M}

theorem present_pick (pos : Bool) (c e : M) (hb : Present t H B x b) :
    ∃ i, Present t H B x i ∧ pick pos c b e i := by
  obtain ⟨i,h⟩ := exists_pick pos c b e
  exact ⟨i,hb.down h.1,h⟩

end Bounded

end Cardinals.Triples.Selection
end
