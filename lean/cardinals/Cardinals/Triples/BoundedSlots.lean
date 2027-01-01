module

public import Cardinals.Triples.BoundedPick

/-!
# Numerical vectors and bounded tests at rank zero

Only entries have to be present. Numerical values are unchanged
under every action, so arbitrary arithmetic predicates on this
slot are persistent. The test below uses two additional entries,
the bound and the proposed output.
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

variable {q : Bool} {g a m H B : M} {t : Valid q g a m}
    {x : Labels m} {b : M}

def vector (t : Valid q g a m) (B H : M) : Slots t (point t B H) where
  valid y e := ∀ j < len e, Present t H B y (e.[j])
  send _ _ _ _ e := e
  defined := by
    have : ℒₒᵣ-function₂[M] nth :=
      FFL.FirstOrder.Defined.to_definable ⟨nth_defined.df⟩
    have : ℒₒᵣ-function₁[M] len :=
      FFL.FirstOrder.Defined.to_definable ⟨len_defined.df⟩
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := len)
      infer_instance
    apply DefinableRel₃.comp (P := Present t H)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := nth) <;> infer_instance
  send_defined := by infer_instance
  closed f y z _ ha yz _ j hj :=
    Present.mono (y := y) (y' := z) (ha j hj) (t.table.le_trans (f.grows y) yz)
  identity _ _ _ _ _ _ := rfl
  compose _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  fixed _ _ _ _ _ _ _ _ := rfl

theorem valid_iff {n : ℕ} (v : Fin n → M) :
    (vector t B H).valid x (matrixToVec v) ↔ ∀ i, Present t H B x (v i) := by
  change (∀ j < len (matrixToVec v), Present t H B x ((matrixToVec v).[j])) ↔ _
  rw [matrixToVec_len]
  constructor
  · intro h i
    simpa only [matrixToVec_nth] using h (i : M) (by exact_mod_cast i.isLt)
  intro h j hj
  obtain ⟨i,rfl⟩ := eq_fin_of_lt_nat hj
  rw [matrixToVec_nth]
  exact h i

def test (t : Valid q g a m) (B H : M) (R : M → Prop) (d : ℒₒᵣ-predicate R) :
    RankTest (vector t B H) 0 where
  holds _ e := R e
  defined := by apply DefinablePred.comp (P := R); infer_instance
  image _ _ _ _ _ h := h
  grow _ _ _ _ h := h

def query (pos : Bool) (c v : M) : Prop := pick pos c (v.[0]) (sndIdx (sndIdx v)) (v.[1])

theorem query_def (pos : Bool) (c : M) : ℒₒᵣ-predicate (query pos c) := by
  have := pick_def (M := M) pos
  have : ℒₒᵣ-function₂[M] nth :=
    FFL.FirstOrder.Defined.to_definable ⟨nth_defined.df⟩
  have : ℒₒᵣ-function₁[M] sndIdx :=
    FFL.FirstOrder.Defined.to_definable ⟨sndIdx_defined.df⟩
  unfold query
  definability

def search (t : Valid q g a m) (B H : M) (pos : Bool) (c : M) : RankTest (vector t B H) 0 :=
  test t B H (query pos c) (query_def pos c)

theorem search_iff (S : M) (pos : Bool) (c b i e : M) :
    (search t B H pos c).holds S (b ∷ i ∷ e) ↔ pick pos c b e i := by
  change query pos c _ ↔ _
  simp [query]

/-- Realize a search by adding just one present value to the assignment. -/
theorem extend {n : ℕ} (S : M) (pos : Bool) (c : M) (v : Fin n → M)
    (hb : Present t H B x b) (hv : ∀ i, Present t H B x (v i)) :
    ∃ i, (vector t B H).valid x (b ∷ i ∷ matrixToVec v) ∧
      (search t B H pos c).holds S (b ∷ i ∷ matrixToVec v) := by
  obtain ⟨i,hi,h⟩ := present_pick pos c (matrixToVec v) hb
  refine ⟨i,(valid_iff (b :> i :> v)).mpr ?_,(search_iff _ _ _ _ _ _).mpr h⟩
  intro j
  cases j using Fin.cases with
  | zero => exact hb
  | succ k =>
    cases k using Fin.cases with
    | zero => exact hi
    | succ k => exact hv k

end Bounded

end Cardinals.Triples.Selection
end
