module

public import Cardinals.Triples.SetSyntax

/-!
# Assigning names to the variables of membership formulas

A code has two vectors, for bound and free variables respectively.
Lookup beyond a vector gives zero. Project every entry to the domain
of names, so even zero or malformed codes give total assignments.
All variable indices and binder depths belong to the arithmetic model.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Only nonemptiness and an arithmetic definition of the domain are needed.
Different names may still be equivalent in the eventual interpretation. -/
structure Names (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  name : M → Prop
  defined : ℒₒᵣ-predicate name
  base : M
  named : name base

namespace Names
variable (D : Names M) {i n m w e f t x : M}

open Classical in
def read (x : M) : M := if D.name x then x else D.base

theorem read_name (x : M) : D.name (D.read x) := by
  unfold read
  split
  · assumption
  · exact D.named

theorem read_eq (hx : D.name x) : D.read x = x := by simp [read,hx]

theorem read_def : ℒₒᵣ-function₁ D.read := by
  have := D.defined
  have g : ℒₒᵣ-relation[M] (fun y x => (D.name x → y = x) ∧ (¬D.name x → y = D.base)) := by
    definability
  apply g.of_iff
  intro v
  change v 0 = D.read (v 1) ↔ _
  by_cases h : D.name (v 1) <;> simp [read,h]

def bound (e i : M) := D.read (e.[0].[i])
def param (e i : M) := D.read (e.[1].[i])

/-- Binder extension and extension of the free assignment are independent. -/
def push (x e : M) : M := ?[x ∷ e.[0], e.[1]]
def addFree (x e : M) : M := ?[e.[0], x ∷ e.[1]]
def dropFree (e : M) : M := ?[e.[0], sndIdx (e.[1])]

/-- The tag of a bound variable is 0 and that of a free variable is 1. -/
def val (e t : M) := D.read (e.[fstIdx t].[sndIdx t])

@[simp] theorem val_bvar (e i : M) : D.val e (qqBvar i) = D.bound e i := by
  simp [val,bound,qqBvar,fstIdx,sndIdx]
@[simp] theorem val_fvar (e i : M) : D.val e (qqFvar i) = D.param e i := by
  simp [val,param,qqFvar,fstIdx,sndIdx]

theorem val_name (e t : M) : D.name (D.val e t) := D.read_name _

@[simp] theorem bound_push_zero (x e : M) : D.bound (push x e) 0 = D.read x := by
  simp [bound,push]
@[simp] theorem bound_push_succ (x e i : M) :
    D.bound (push x e) (i+1) = D.bound e i := by simp [bound,push]
@[simp] theorem param_push (x e i : M) : D.param (push x e) i = D.param e i := by
  simp [param,push]
@[simp] theorem param_addFree_zero (x e : M) : D.param (addFree x e) 0 = D.read x := by
  simp [param,addFree]
@[simp] theorem param_addFree_succ (x e i : M) :
    D.param (addFree x e) (i+1) = D.param e i := by simp [param,addFree]
@[simp] theorem param_dropFree (e i : M) :
    D.param (dropFree e) i = D.param e (i+1) := by simp [param,dropFree,nth_succ]

/-- This reduction uses the actual formula defining a function symbol in
the set language, so it excludes nonstandard symbol codes as well. -/
theorem vars (h : IsSemiterm ℒₛₑₜ n t) :
    (∃ i < n, t = qqBvar i) ∨ ∃ i, t = qqFvar i := by
  rcases h.case with a | b | ⟨k,r,_,hr,_,_⟩
  · exact .inl a
  · exact .inr b
  change M ⊧/![k,r] (“a b. ⊥” : ArithmeticSemisentence 2) at hr
  simp at hr

theorem rels {k r : M} (h : (ℒₛₑₜ).IsRel k r) : k = 2 ∧ (r = 0 ∨ r = 1) := by
  change M ⊧/![k,r] (“a b. a = 2 ∧ (b = 0 ∨ b = 1)” : ArithmeticSemisentence 2) at h
  simpa using h

theorem val_raise (h : IsSemiterm ℒₛₑₜ n t) (x e : M) :
    D.val (push x e) (termBShift ℒₛₑₜ t) = D.val e t := by
  rcases vars h with ⟨i,_,rfl⟩ | ⟨i,rfl⟩ <;> simp

/-- The target assignment has an extra free slot at the front. -/
def Move (n e f : M) : Prop :=
  (∀ i < n, D.bound f i = D.bound e i) ∧ ∀ i, D.param f (i+1) = D.param e i

/-- Bound entries are obtained by evaluating the substitution vector in f.
The second arity is supplied separately by the typing judgement for w. -/
def Sub (n _m w e f : M) : Prop :=
  (∀ i < n, D.val f (w.[i]) = D.bound e i) ∧ ∀ i, D.param f i = D.param e i

local instance nth_arith : ℒₒᵣ-function₂[M] nth :=
  FFL.FirstOrder.Defined.to_definable ⟨nth_defined.df⟩
local instance fst_arith : ℒₒᵣ-function₁[M] fstIdx :=
  FFL.FirstOrder.Defined.to_definable ⟨fstIdx_defined.df⟩
local instance snd_arith : ℒₒᵣ-function₁[M] sndIdx :=
  FFL.FirstOrder.Defined.to_definable ⟨sndIdx_defined.df⟩
local instance adjoin_arith : ℒₒᵣ-function₂[M] adjoin :=
  FFL.FirstOrder.Defined.to_definable ⟨adjoin_defined.df⟩

theorem val_def : ℒₒᵣ-function₂ D.val := by
  have := D.read_def
  unfold val
  definability

theorem push_def : ℒₒᵣ-function₂[M] push := by
  unfold push
  definability

theorem move_def : ℒₒᵣ-relation₃ D.Move := by
  have := D.read_def
  unfold Move bound param
  definability

theorem sub_def : ℒₒᵣ-relation₅ D.Sub := by
  have := D.read_def
  unfold Sub val bound param
  definability

theorem shift_val (move : D.Move n e f) (ht : IsSemiterm ℒₛₑₜ n t) :
    D.val f (termShift ℒₛₑₜ t) = D.val e t := by
  rcases vars ht with ⟨i,hi,rfl⟩ | ⟨i,rfl⟩
  · simpa using move.1 i hi
  · simpa using move.2 i

theorem subst_val (sub : D.Sub n m w e f) (ht : IsSemiterm ℒₛₑₜ n t) :
    D.val f (termSubst ℒₛₑₜ w t) = D.val e t := by
  rcases vars ht with ⟨i,hi,rfl⟩ | ⟨i,rfl⟩
  · simpa using sub.1 i hi
  · simpa using sub.2 i

theorem lift_move (h : D.Move n e f) (x : M) :
    D.Move (n+1) (push x e) (push x f) := by
  refine ⟨?_,fun i => by simpa using h.2 i⟩
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · simp
  · simpa using h.1 i (by simpa using hi)

theorem lift_sub (h : D.Sub n m w e f) (hw : IsSemitermVec ℒₛₑₜ n m w) (x : M) :
    D.Sub (n+1) (m+1) (qVec ℒₛₑₜ w) (push x e) (push x f) := by
  refine ⟨?_,fun i => by simpa using h.2 i⟩
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · simp [qVec]
  · have lt : i < n := by simpa using hi
    rw [qVec,hw.lh,nth_adjoin_succ,nth_termBShiftVec hw.isUTerm lt,
      D.val_raise (hw.nth lt),bound_push_succ]
    exact h.1 _ lt

theorem drop (e : M) : D.Move 0 (dropFree e) e :=
  ⟨by simp,fun i => (D.param_dropFree e i).symm⟩

theorem fresh (e x : M) : D.Move 0 e (addFree x e) :=
  ⟨by simp,fun i => D.param_addFree_succ x e i⟩

theorem single (e t : M) : D.Sub 1 0 ?[t] (push (D.val e t) e) e := by
  refine ⟨?_,fun i => (D.param_push _ _ i).symm⟩
  intro i hi
  have eq : i = 0 := by simpa using hi
  rw [eq,nth_adjoin_zero,bound_push_zero,D.read_eq (D.val_name e t)]

theorem fresh_sub (e : M) (hx : D.name x) :
    D.Sub 1 0 ?[qqFvar 0] (push x (addFree x e)) (addFree x e) := by
  simpa [D.read_eq hx] using D.single (addFree x e) (qqFvar 0)

end Names

end Cardinals.Triples.Selection
end
