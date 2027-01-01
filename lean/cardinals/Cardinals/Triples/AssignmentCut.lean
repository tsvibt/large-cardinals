module

public import Cardinals.Triples.AssignmentNumerals

/-!
# The image of the arithmetic domain in the interpreted ω

Membership below a numeral is exactly the image of the smaller numerals.
Addition and multiplication are preserved by induction on their first
argument. All inductions are on arithmetic predicates on codes.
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

open Cardinals.Omega
namespace Names.Presents
variable {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] (s : D.Presents R V) (a : D.Reads A R)
    [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem number_mem (n : M) : s.number a n ∈ (ω : V) := by
  obtain ⟨w,hw⟩ := s.view_onto (ω : V)
  have := s.mem_def a
  have := denotes_def A
  let P (i : M) := ∃ x, Denotes A i x ∧ s.Inside x w
  have eq (i : M) : P i ↔ s.number a i ∈ (ω : V) := by
    unfold P Inside
    simp only [s.denotes_iff a,hw]
    constructor
    · rintro ⟨x,hx,t⟩
      exact hx ▸ t
    intro t
    obtain ⟨x,hx⟩ := s.view_onto (s.number a i)
    exact ⟨x,hx,hx.symm ▸ t⟩
  refine (eq n).mp (Descent.induction (P := P) (by clear eq; unfold P; definability) ?_ ?_ n)
  · rw [eq,s.number_zero]
    exact zero_mem_ω
  intro i h
  rw [eq,s.number_succ]
  exact ω_succ_closed ((eq i).mp h)

theorem members (n : M) (z : V) : z ∈ s.number a n ↔ ∃ m < n, z = s.number a m := by
  obtain ⟨y,rfl⟩ := s.view_onto z
  have := s.mem_def a
  have := denotes_def A
  let P (i : M) := ∀ x, Denotes A i x → (s.Inside y x ↔ ∃ m < i, Denotes A m y)
  have eq (i : M) : P i ↔ (s.view y ∈ s.number a i ↔ ∃ m < i, s.view y = s.number a m) := by
    unfold P Inside
    simp only [s.denotes_iff a]
    constructor
    · obtain ⟨x,hx⟩ := s.view_onto (s.number a i)
      exact fun h => hx ▸ h x hx
    intro h x hx
    rw [hx]
    exact h
  refine (eq n).mp (Descent.induction (P := P) (by clear eq; unfold P; definability) ?_ ?_ n)
  · simp [eq,s.number_zero,zero_def]
  intro i h
  rw [eq,s.number_succ,mem_succ_iff,(eq i).mp h]
  constructor
  · rintro (hi | ⟨m,hm,t⟩)
    · exact ⟨i,lt_succ_iff_le.mpr le_rfl,hi⟩
    · exact ⟨m,lt_succ_iff_le.mpr hm.le,t⟩
  rintro ⟨m,hm,t⟩
  rcases (lt_succ_iff_le.mp hm).eq_or_lt with rfl | l
  · exact .inl t
  · exact .inr ⟨m,l,t⟩

theorem number_injective : Function.Injective (s.number a) := by
  intro n m eq
  have strict (i j : M) (lt : i < j) : s.number a i ≠ s.number a j := by
    have t := (s.members a j _).mpr ⟨i,lt,rfl⟩
    exact fun h => mem_irrefl _ (h ▸ t)
  exact le_antisymm (le_of_not_gt fun h => strict _ _ h eq.symm)
    (le_of_not_gt fun h => strict _ _ h eq)

theorem number_lt (n m : M) : s.number a n ∈ s.number a m ↔ n < m := by
  rw [s.members a]
  exact ⟨fun ⟨k,hk,t⟩ => (s.number_injective a t).symm ▸ hk,fun h => ⟨n,h,rfl⟩⟩

/-- Pull a binary operation graph back along the numeral map. -/
def Graph (s : D.Presents R V) (a : D.Reads A R) (f : V → V → V) (z x y : M) :=
  s.number a z = f (s.number a x) (s.number a y)

theorem graph_def (f : V → V → V) (φ : SetTheorySemisentence 3)
    (spec : ∀ u v w : V, (V ⊧/![u,v,w] φ) ↔ u = f v w) :
    ℒₒᵣ-relation₃[M] (s.Graph a f) := by
  have := denotes_def A
  have := A.satDef
  have := push_def (M := M)
  have h : ℒₒᵣ-relation₃[M] (fun z x y => ∃ u v w, Denotes A z u ∧ Denotes A x v ∧
      Denotes A y w ∧ A.sat (push u (push v (push w 0))) ⌜φ⌝) := by definability
  apply h.of_iff
  intro b
  have t (u v w : M) : s.tuple 3 (push u (push v (push w 0))) = ![s.view u,s.view v,s.view w] := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl | rfl | rfl <;> simp [tuple,view,bound,push]
  simp only [Graph,s.denotes_iff a,s.standard a,t,spec]
  constructor
  · intro eq
    obtain ⟨u,hu⟩ := s.view_onto (s.number a (b 0))
    obtain ⟨v,hv⟩ := s.view_onto (s.number a (b 1))
    obtain ⟨w,hw⟩ := s.view_onto (s.number a (b 2))
    exact ⟨u,v,w,hu,hv,hw,by rw [hu,hv,hw]; exact eq⟩
  rintro ⟨u,v,w,hu,hv,hw,eq⟩
  rwa [hu,hv,hw] at eq

theorem number_add (n m : M) : s.number a (n + m) = plus (s.number a n) (s.number a m) := by
  have := s.graph_def a plus plusSpec.resultDef (by intro u v w; simp)
  have d : ℒₒᵣ-predicate[M] (fun i => s.Graph a plus (i + m) i m) := by definability
  refine Descent.induction (P := fun i => s.number a (i+m) = plus (s.number a i) (s.number a m))
    d ?_ ?_ n
  · rw [zero_add,s.number_zero,plus_zero]
  intro i h
  rw [show i+1+m = i+m+1 by rw [add_right_comm],s.number_succ,s.number_succ,
    plus_succ (s.number_mem a _),h]

theorem number_mul (n m : M) : s.number a (n * m) = times (s.number a n) (s.number a m) := by
  have := s.graph_def a times timesSpec.resultDef (by intro u v w; simp)
  have d : ℒₒᵣ-predicate[M] (fun i => s.Graph a times (i * m) i m) := by definability
  refine Descent.induction (P := fun i => s.number a (i*m) = times (s.number a i) (s.number a m))
    d ?_ ?_ n
  · rw [zero_mul,s.number_zero,times_zero]
  intro i h
  rw [add_mul,one_mul,s.number_add,s.number_succ,times_succ (s.number_mem a _),h]

end Names.Presents

end Cardinals.Triples.Selection
end
