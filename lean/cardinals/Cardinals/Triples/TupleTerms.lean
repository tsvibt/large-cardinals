module

public import Cardinals.Triples.TupleContext
public import Cardinals.Triples.AssignmentCodes

/-!
# From terms to physical coordinates

Free variables start after the bound variables. The same finite
free-variable block suffices at every depth below a syntax cutoff.
No claim about the magnitude of a raw vector encoding is needed.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
variable {n m i e a k R v u D N x : V}

local instance nth_arith : ℒₒᵣ-function₂[V] nth :=
  FFL.FirstOrder.Defined.to_definable ⟨nth_defined.df⟩
local instance fstTermDef : ℒₒᵣ-function₁[V] fstIdx :=
  FFL.FirstOrder.Defined.to_definable ⟨fstIdx_defined.df⟩
local instance sndTermDef : ℒₒᵣ-function₁[V] sndIdx :=
  FFL.FirstOrder.Defined.to_definable ⟨sndIdx_defined.df⟩

def position (n u : V) := Syntax.mux (fstIdx u) 0 (sndIdx u) (sndIdx u+n)

instance position_def : ℒₒᵣ-function₂[V] position := by
  unfold position
  apply DefinableFunction₄.comp (F := Syntax.mux)
  · apply DefinableFunction₁.comp (F := fstIdx); infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := sndIdx); infer_instance
  apply DefinableFunction₂.comp (F := (· + ·))
  · apply DefinableFunction₁.comp (F := sndIdx); infer_instance
  infer_instance

theorem bound_position (n i : V) : position n (qqBvar i) = i := by
  simp [position,Syntax.mux,qqBvar,fstIdx,sndIdx]

theorem free_position (n i : V) : position n (qqFvar i) = i+n := by
  simp [position,Syntax.mux,qqFvar,fstIdx,sndIdx]

def Enough (D N : V) :=
  ∀ k R v, ⟪k,R,v⟫ ≤ N → sndIdx (v.[0]) ≤ D ∧ sndIdx (v.[1]) ≤ D

theorem enough (N : V) : ∃ D, Enough D N := by
  have ar : ℒₒᵣ-relation[V] (fun u z => z =
      ⟪sndIdx ((π₂ (π₂ u)).[0]),sndIdx ((π₂ (π₂ u)).[1])⟫) := by
    definability
  obtain ⟨D,hd⟩ := bounded_image ar (N+1) (fun _ _ => ⟨_,rfl⟩)
  refine ⟨D,fun k R v hv => ?_⟩
  obtain ⟨z,lt,hz⟩ := hd _ (le_iff_lt_succ.mp hv)
  simp only [pi₂_pair] at hz
  rw [hz] at lt
  exact ⟨(le_pair_left _ _).trans lt.le,(le_pair_right _ _).trans lt.le⟩

theorem position_lt (sf : IsSemiterm ℒₛₑₜ n u) (small : sndIdx u ≤ D) :
    position n u < width D n := by
  rcases Names.vars sf with ⟨j,lt,rfl⟩ | ⟨j,rfl⟩
  · rw [bound_position,width,add_comm (D+1)]
    exact lt.trans_le le_self_add
  rw [free_position,width]
  simp [qqFvar,sndIdx] at small
  exact add_lt_add_left (le_iff_lt_succ.mp small) n

def argsAt (n v a : V) := ⟪item a (position n (v.[0])),item a (position n (v.[1]))⟫

instance argsAt_def : ℒₒᵣ-function₃[V] argsAt := by
  unfold argsAt
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₂.comp (F := item)
    · infer_instance
    apply DefinableFunction₂.comp (F := position)
    · infer_instance
    apply DefinableFunction₂.comp (F := nth) <;> infer_instance
  apply DefinableFunction₂.comp (F := item)
  · infer_instance
  apply DefinableFunction₂.comp (F := position)
  · infer_instance
  apply DefinableFunction₂.comp (F := nth) <;> infer_instance

def Matches (A : Names V) (ρ : V → V) (D n e a : V) :=
  (∀ i < n, item a i = ρ (A.bound e i)) ∧
  ∀ i ≤ D, item a (i+n) = ρ (A.param e i)

variable {A : Names V} {ρ : V → V}

theorem Matches.push (h : Matches A ρ D n e a) (hx : A.name x) :
    Matches A ρ D (n+1) (Names.push x e) ⟪a,ρ x⟫ := by
  constructor
  · intro j hj
    rcases zero_or_succ j with rfl | ⟨j,rfl⟩
    · rw [item_zero,pi₂_pair,A.bound_push_zero,A.read_eq hx]
    rw [item_shift,pi₁_pair,A.bound_push_succ]
    exact h.1 _ (lt_iff_succ_le.mpr (lt_succ_iff_le.mp hj))
  intro j hj
  rw [← add_assoc,item_shift,pi₁_pair,A.param_push]
  exact h.2 _ hj

theorem Matches.value (h : Matches A ρ D n e a)
    (sf : IsSemiterm ℒₛₑₜ n u) (small : sndIdx u ≤ D) :
    item a (position n u) = ρ (A.val e u) := by
  rcases Names.vars sf with ⟨j,lt,rfl⟩ | ⟨j,rfl⟩
  · rw [bound_position,A.val_bvar]
    exact h.1 _ lt
  rw [free_position,A.val_fvar]
  simp [qqFvar,sndIdx] at small
  exact h.2 _ small

theorem Matches.args (h : Matches A ρ D n e a) (size : Enough D N)
    (hr : (ℒₛₑₜ).IsRel k R) (hv : IsSemitermVec ℒₛₑₜ k n v) (fit : ⟪k,R,v⟫ ≤ N) :
    argsAt n v a = ⟪ρ (A.val e (v.[0])),ρ (A.val e (v.[1]))⟫ := by
  have h0 : (0 : V) < k := by rw [(Names.rels hr).1]; simp
  have h1 : (1 : V) < k := by rw [(Names.rels hr).1]; simp
  obtain ⟨l,r⟩ := size k R v fit
  rw [argsAt,h.value (hv.nth h0) l,h.value (hv.nth h1) r]

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
