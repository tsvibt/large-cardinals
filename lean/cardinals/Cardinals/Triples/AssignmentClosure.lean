module

public import Cardinals.Triples.AssignmentLaws

/-!
# Removing universal closure from actual schema instances

The number of binders may be nonstandard. First prove that removing the
entire free vector preserves a closed matrix. Then use internal induction
on quantifier count and substitute the vector of free variables from
Reflection.IsClosure. Only the open body remains to be verified.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Names

def Agree (D : Names M) (n e f : M) : Prop :=
  (∀ i < n, D.bound f i = D.bound e i) ∧ ∀ i, D.param f i = D.param e i

local instance vec_fn : ℒₒᵣ-function₂[M] nth :=
  FFL.FirstOrder.Defined.to_definable ⟨nth_defined.df⟩
local instance cons_fn : ℒₒᵣ-function₂[M] adjoin :=
  FFL.FirstOrder.Defined.to_definable ⟨adjoin_defined.df⟩
local instance len_fn : ℒₒᵣ-function₁[M] len :=
  FFL.FirstOrder.Defined.to_definable ⟨len_defined.df⟩

theorem agree_def (D : Names M) : ℒₒᵣ-relation₃ D.Agree := by
  have := D.read_def
  unfold Agree bound param
  definability

theorem agree_lift (D : Names M) {n e f : M} (h : D.Agree n e f) (x : M) :
    D.Agree (n+1) (push x e) (push x f) := by
  refine ⟨?_,fun i => by simpa using h.2 i⟩
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · simp
  · simpa using h.1 i (by simpa using hi)

theorem agree_val (D : Names M) {n e f t : M} (h : D.Agree n e f)
    (ht : IsSemiterm ℒₛₑₜ n t) : D.val f t = D.val e t := by
  rcases vars ht with ⟨i,hi,rfl⟩ | ⟨i,rfl⟩
  · simpa using h.1 i hi
  · simpa using h.2 i

end Names

namespace Names.Reads
attribute [local instance] len_fn cons_fn vec_fn
variable {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}
    (a : D.Reads A R)
    {n m e f w k r v p q t : M}
include a

theorem coincidence (h : D.Agree n e f) (hp : IsSemiformula ℒₛₑₜ n p) :
    A.sat f p ↔ A.sat e p := by
  refine A.congr_iff D.agree_def ?_ ?_ h (a.ok _ _) (a.ok _ _) hp
  · intro j u z x r _ _ _
    rw [a.binder,a.binder]
    exact D.agree_lift r x
  intro j u z k r v h _ _ hr hv
  have h0 : (0 : M) < k := by rw [(rels hr).1]; simp
  have h1 : (1 : M) < k := by rw [(rels hr).1]; simp
  rw [a.binary hr hv,a.binary hr hv,
    D.agree_val h (hv.nth h0),D.agree_val h (hv.nth h1)]

private theorem erase (hp : (ℒₛₑₜ).IsSemisentence n p) (b u : M) :
    A.sat ?[b,u] p ↔ A.sat ?[b,0] p := by
  let P (l : M) := ∀ v : M, len v = l → (A.sat ?[b,v] p ↔ A.sat ?[b,0] p)
  have dp : ℒₒᵣ-predicate P := by
    have := A.satDef
    unfold P
    definability
  refine Descent.induction dp ?_ ?_ (len u) u rfl
  · intro v hv
    rw [len_zero_iff_eq_nil.mp hv]
  intro l ih v hv
  rcases nil_or_adjoin v with rfl | ⟨x,z,rfl⟩
  · simp at hv
  have h : D.Move n ?[b,z] ?[b,x ∷ z] := by simp [Move,bound,param]
  have a' := a.environments.move_iff h (a.ok _ _) (a.ok _ _) hp.isSemiformula
  rw [hp.shift_eq] at a'
  exact a'.trans (ih z (by simpa using hv))

/-- The free part of the assignment is immaterial even for a matrix
with an internally nonstandard number of bound variables. -/
theorem closed (hp : (ℒₛₑₜ).IsSemisentence n p)
    (hb : ∀ i < n, D.bound f i = D.bound e i) : A.sat f p ↔ A.sat e p := by
  have clear (u : M) : A.sat u p ↔ A.sat ?[u.[0],0] p := by
    have h : D.Agree n ?[u.[0],u.[1]] u := by simp [Agree,bound,param]
    exact (a.coincidence h hp.isSemiformula).trans (a.erase hp _ _)
  have h : D.Agree n ?[e.[0],0] ?[f.[0],0] := by
    simpa [Agree,bound,param] using (show ∀ i < n, D.bound f i = D.bound e i from hb)
  exact (clear f).trans ((a.coincidence h hp.isSemiformula).trans (clear e).symm)

private theorem all_one (hp : IsSemiformula ℒₛₑₜ (n+1) p) :
    (∀ e, A.sat e (qqAll p)) ↔ ∀ e, A.sat e p := by
  constructor
  · intro h e
    let f : M := ?[sndIdx (e.[0]), e.[1]]
    have hx : A.name (D.bound e 0) := (a.names _).mpr (D.read_name _)
    have hit := (A.univ (a.ok n f) hp).mp (h f) _ hx
    rw [a.binder] at hit
    have same : D.Agree (n+1) e (push (D.bound e 0) f) := by
      refine ⟨?_,fun i => by simp [f,param,push]⟩
      intro i _
      rcases zero_or_succ i with rfl | ⟨i,rfl⟩
      · exact (D.bound_push_zero _ _).trans (D.read_eq ((a.names _).mp hx))
      · rw [bound_push_succ]
        simp [f,bound,nth_succ]
    exact (a.coincidence same hp).mp hit
  intro h e
  exact (A.univ (a.ok n e) hp).mpr fun _ _ => h _

theorem all_many (hp : IsSemiformula ℒₛₑₜ n p) :
    (∀ e, A.sat e (qqAlls p n)) ↔ ∀ e, A.sat e p := by
  let P (j : M) := ∀ b : M, IsSemiformula ℒₛₑₜ j b →
    ((∀ e, A.sat e (qqAlls b j)) ↔ ∀ e, A.sat e b)
  have dp : ℒₒᵣ-predicate P := by
    have := A.satDef
    have := sf_def (M := M) ℒₛₑₜ
    have : ℒₒᵣ-function₂[M] qqAlls := FFL.FirstOrder.Defined.to_definable ⟨qqAlls_defined.df⟩
    unfold P
    definability
  refine Descent.induction dp ?_ ?_ n p hp
  · intro b _
    simp
  intro j ih b hb
  rw [qqAlls_succ']
  exact (ih _ (IsSemiformula.all.mpr hb)).trans (a.all_one hb)

/-- Eliminate the precise closure relation used by the axiom tester. -/
theorem closure (h : Reflection.IsClosure ℒₛₑₜ p q) :
    (∀ e, A.sat e p) ↔ ∀ e, A.sat e q := by
  obtain ⟨b,hb,rfl,rfl⟩ := h
  let j := bv ℒₛₑₜ b
  have w : IsSemitermVec ℒₛₑₜ j 0 (fvarVec j) := by
    refine IsSemitermVec.iff.mpr ⟨len_fvarVec j,?_⟩
    intro i hi
    rw [nth_fvarVec j i hi]
    simp
  have step (u : M) : A.sat u (subst ℒₛₑₜ (fvarVec j) b) ↔ A.sat ?[u.[1],u.[1]] b := by
    refine a.simultaneous ?_ w hb.isSemiformula
    refine ⟨?_,fun i => by simp [param]⟩
    intro i hi
    rw [nth_fvarVec j i hi,val_fvar]
    simp [param,bound]
  rw [a.all_many hb.isSemiformula]
  refine ⟨fun h u => (step u).mpr (h _),?_⟩
  intro all e
  have h := (step ?[0,e.[0]]).mp (all _)
  exact (a.closed hb (fun _ _ => by simp [bound])).mp h

end Names.Reads

end Cardinals.Triples.Selection
end
