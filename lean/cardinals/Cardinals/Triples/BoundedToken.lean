module

public import Cardinals.Triples.BoundedStore

/-!
# Arithmetic code for a numerical search test

Use a tag, the bounded code, the bound name, the output name and
a vector of parameter names. The enclosing instruction set can
choose different tags for witnesses and counterexamples.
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

namespace Bounded.Store

local instance nth_fn : ℒₒᵣ-function₂[M] nth :=
  FFL.FirstOrder.Defined.to_definable ⟨nth_defined.df⟩
local instance len_fn : ℒₒᵣ-function₁[M] len :=
  FFL.FirstOrder.Defined.to_definable ⟨len_defined.df⟩

def lookup (w names e : M) :=
  len e = len names ∧ ∀ j < len names, e.[j] = value w (names.[j])

theorem lookup_def : ℒₒᵣ-relation₃[M] lookup := by
  have := value_def (M := M)
  unfold lookup
  definability

theorem lookup_iff {k : ℕ} (w : M) (ρ : Fin k → M) (e : M) :
    lookup w (matrixToVec ρ) e ↔ e = matrixToVec (value w ∘ ρ) := by
  unfold lookup
  rw [matrixToVec_len]
  have agree (j : M) (hj : j < (k : M)) :
      (matrixToVec (value w ∘ ρ)).[j] = value w ((matrixToVec ρ).[j]) := by
    obtain ⟨i,rfl⟩ := eq_fin_of_lt_nat hj
    rw [matrixToVec_nth,matrixToVec_nth]
    rfl
  constructor
  · rintro ⟨hl,h⟩
    exact nth_ext' _ hl (matrixToVec_len _) fun j hj => (h j hj).trans (agree j hj).symm
  rintro rfl
  exact ⟨matrixToVec_len _,agree⟩

def token (tag c b i names : M) := ⟪tag,c,b,i,names⟫

def read (pos : Bool) (w p : M) :=
  ∃ e, lookup w (tail 4 p) e ∧ pick pos (π₁ (tail 1 p))
    (value w (π₁ (tail 2 p))) e (value w (π₁ (tail 3 p)))

theorem read_def (pos : Bool) : ℒₒᵣ-relation[M] (read pos) := by
  have := lookup_def (M := M)
  have := value_def (M := M)
  have := pick_def (M := M) pos
  have := tail_def (M := M) 1
  have := tail_def (M := M) 2
  have := tail_def (M := M) 3
  have := tail_def (M := M) 4
  unfold read
  definability

theorem read_token {k : ℕ} (pos : Bool) (w tag c b i : M) (ρ : Fin k → M) :
    read pos w (token tag c b i (matrixToVec ρ)) ↔
      query pos c (value w b ∷ value w i ∷ matrixToVec (value w ∘ ρ)) := by
  simp [read,token,tail,lookup_iff,query]

theorem tail_le (n : ℕ) (w : M) : tail n w ≤ w := by
  induction n generalizing w with
  | zero => exact le_rfl
  | succ n ih => exact (ih _).trans (pi₂_le_self w)

theorem read_local (pos : Bool) : Local (M := M) (read pos) := by
  rintro w v p _ old ⟨e,⟨lenE,get⟩,ok⟩
  refine ⟨e,⟨lenE,fun j hj => ?_⟩,?_⟩
  · rw [old _ ((nth_le _ _).trans (tail_le _ _))]
    exact get j hj
  rw [old _ ((pi₁_le_self _).trans (tail_le 2 p)),old _ ((pi₁_le_self _).trans (tail_le 3 p))]
  exact ok

end Bounded.Store

end Cardinals.Triples.Selection
end
