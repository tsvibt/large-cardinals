module

public import Cardinals.Triples.AssignmentNumerals

/-!
# Replacing representatives inside a nonstandard matrix

Prove invariance at the internal arity by definable induction on syntax.
The free vector is unchanged. Bound entries need only agree on the
sets represented, rather than on their numerical codes.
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

namespace Names.Presents
variable {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] (s : D.Presents R V) (a : D.Reads A R)
    {n e f i t x y u v : M}

def Equivalent (n e f : M) :=
  (∀ i < n, s.Same e.[0].[i] f.[0].[i]) ∧ e.[1] = f.[1]

include a in
theorem equivalent_def : ℒₒᵣ-relation₃[M] s.Equivalent := by
  have := s.eq_def a
  have dn : ℒₒᵣ-function₂[M] nth :=
    FFL.FirstOrder.Defined.to_definable ⟨nth_defined.df⟩
  unfold Equivalent
  definability

theorem extend (h : s.Equivalent n e f) (x : M) :
    s.Equivalent (n+1) (push x e) (push x f) := by
  refine ⟨?_,by simpa [push] using h.2⟩
  intro j hj
  rcases zero_or_succ j with rfl | ⟨j,rfl⟩
  · simp [push,Same]
  simpa [push] using h.1 j (by simpa using hj)

theorem val_eq (h : s.Equivalent n e f) (ht : IsSemiterm ℒₛₑₜ n t) :
    s.obj (D.val e t) = s.obj (D.val f t) := by
  rcases vars ht with ⟨j,hj,rfl⟩ | ⟨j,rfl⟩
  · rw [val_bvar,val_bvar]
    exact h.1 j hj
  rw [val_fvar,val_fvar,param,param,h.2]

include a

theorem exchange (ht : IsSemiformula ℒₛₑₜ n t) (h : s.Equivalent n e f) :
    A.sat e t ↔ A.sat f t := by
  symm
  refine A.congr_iff (s.equivalent_def a) ?_ ?_ h (a.ok _ _) (a.ok _ _) ht
  · intro j g k x p _ _ _
    rw [a.binder,a.binder]
    exact s.extend p _
  intro j g k l r w p _ _ hr hw
  have h0 : (0 : M) < l := by rw [(rels hr).1]; simp
  have h1 : (1 : M) < l := by rw [(rels hr).1]; simp
  rw [a.binary hr hw,a.binary hr hw]
  rcases (rels hr).2 with rfl | rfl
  · rw [s.equal (D.val_name _ _) (D.val_name _ _),s.equal (D.val_name _ _) (D.val_name _ _),
      s.val_eq p (hw.nth h0),s.val_eq p (hw.nth h1)]
  rw [s.member (D.val_name _ _) (D.val_name _ _),s.member (D.val_name _ _) (D.val_name _ _),
    s.val_eq p (hw.nth h0),s.val_eq p (hw.nth h1)]

theorem exchange_one (ht : IsSemiformula ℒₛₑₜ 1 t) (p : s.Same x u) (b : M) :
    A.sat ?[?[x],b] t ↔ A.sat ?[?[u],b] t := by
  refine s.exchange a ht ⟨?_,by simp⟩
  intro j hj
  have eq : j = 0 := by simpa using hj
  simpa [eq] using p

theorem exchange_two (ht : IsSemiformula ℒₛₑₜ 2 t) (p : s.Same x u) (q : s.Same y v) (b : M) :
    A.sat ?[?[x,y],b] t ↔ A.sat ?[?[u,v],b] t := by
  refine s.exchange a ht ⟨?_,by simp⟩
  intro j hj
  rcases zero_or_succ j with rfl | ⟨j,rfl⟩
  · simpa using p
  have k : j < 1 := by simpa [← one_add_one_eq_two] using hj
  have eq : j = 0 := by simpa using k
  subst j
  simpa using q

end Names.Presents

end Cardinals.Triples.Selection
end
