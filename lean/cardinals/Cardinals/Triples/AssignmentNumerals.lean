module

public import Cardinals.Triples.AssignmentStandard
public import Cardinals.Triples.ProofLines

/-!
# Numerals at arbitrary arithmetic indices

Induction in the source model applies to definable relations on names.
It proves existence and uniqueness up to interpreted equality. A number
of the source need not be a standard natural number of the metatheory.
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

namespace Names

/-- Both the index and the argument are raw arithmetic codes. -/
def Denotes (A : Logic ℒₛₑₜ M) (n x : M) := A.sat (push x 0) (numCode n)

theorem denotes_def (A : Logic ℒₛₑₜ M) : ℒₒᵣ-relation[M] (Denotes A) := by
  have := A.satDef
  have := push_def (M := M)
  have df : ℒₒᵣ-function₁[M] numCode :=
    FFL.FirstOrder.Defined.to_definable ⟨numCode_defined.df⟩
  unfold Denotes
  definability

namespace Presents
variable {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] (s : D.Presents R V) (a : D.Reads A R)

def view (x : M) := s.obj (D.read x)

theorem view_eq {x : M} (hx : D.name x) : s.view x = s.obj x := by
  rw [view,D.read_eq hx]

theorem view_onto (u : V) : ∃ x, s.view x = u := by
  obtain ⟨x,hx,rfl⟩ := s.onto u
  exact ⟨x,s.view_eq hx⟩

theorem tuple_one (x : M) : s.tuple 1 (push x 0) = ![s.view x] := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [tuple,view]

theorem tuple_two (x y : M) : s.tuple 2 (push x (push y 0)) = ![s.view x,s.view y] := by
  funext i
  have h : i = 0 ∨ i = 1 := by revert i; decide
  rcases h with rfl | rfl <;> simp [tuple,view,bound,push]

include a

theorem unary_def (φ : SetTheorySemisentence 1) :
    ℒₒᵣ-predicate[M] (fun x => V ⊧/![s.view x] φ) := by
  have := A.satDef
  have := push_def (M := M)
  have h : ℒₒᵣ-predicate[M] (fun x => A.sat (push x 0) ⌜φ⌝) := by definability
  apply h.of_iff
  intro v
  rw [s.standard a,s.tuple_one]

theorem binary_def (φ : SetTheorySemisentence 2) :
    ℒₒᵣ-relation[M] (fun x y => V ⊧/![s.view x,s.view y] φ) := by
  have := A.satDef
  have := push_def (M := M)
  have h : ℒₒᵣ-relation[M] (fun x y => A.sat (push x (push y 0)) ⌜φ⌝) := by definability
  apply h.of_iff
  intro v
  change (V ⊧/![s.view (v 0),s.view (v 1)] φ) ↔ A.sat (push (v 0) (push (v 1) 0)) ⌜φ⌝
  rw [s.standard a,s.tuple_two]

def Same (x y : M) := s.view x = s.view y
def Inside (x y : M) := s.view x ∈ s.view y

theorem eq_def : ℒₒᵣ-relation[M] s.Same := by
  exact s.binary_def a “x y. x = y”

theorem mem_def : ℒₒᵣ-relation[M] s.Inside := by
  exact s.binary_def a “x y. x ∈ y”

theorem wrap_iff {j : ℕ} (φ : SetTheorySemisentence (j+1)) (n e : M) :
    A.sat e (wrap (numCode n) ⌜φ⌝) ↔
      ∃ x, D.name x ∧ Denotes A n x ∧ (V ⊧/(s.obj x :> s.tuple j e) φ) := by
  have num := (numCode_closed n).isSemiformula
  have hn : IsSemiformula ℒₛₑₜ ((j : M)+1) (numCode n) :=
    ⟨num.isUFormula,num.bv_le.trans le_add_self⟩
  have hp := Sentence.quote_isSemiformula (V := M) φ
  rw [Nat.cast_add,Nat.cast_one] at hp
  rw [wrap,A.ex (a.ok _ e) (by simp [hn,hp] : IsSemiformula ℒₛₑₜ ((j : M)+1) _)]
  refine exists_congr fun x => ?_
  rw [a.names,a.binder,A.conj (a.ok _ _) hn hp,s.standard a]
  refine and_congr_right fun hx => ?_
  rw [s.tuple_push _ hx]
  refine and_congr (a.closed (numCode_closed n) ?_) Iff.rfl
  intro i hi
  have h : i = 0 := by simpa using hi
  simp [h]

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

theorem denotes_zero (x : M) : Denotes A 0 x ↔ s.view x = 0 := by
  unfold Denotes
  rw [← Nat.cast_zero (R := M),numCode_quote,s.standard a]
  simp [s.tuple_one,Iteration.eval_number,ofNat,zero_def]

theorem denotes_succ (n x : M) : Denotes A (n+1) x ↔
    ∃ y, D.name y ∧ Denotes A n y ∧ s.view x = SetTheory.succ (s.obj y) := by
  unfold Denotes
  rw [numCode_succ,s.wrap_iff a (j := 1) increment,s.tuple_one]
  simp [increment,Denotes]

theorem represents (n : M) : ∃ x, ∀ y, Denotes A n y ↔ s.view y = s.view x := by
  have := denotes_def A
  have := s.eq_def a
  refine Descent.induction (P := fun i => ∃ x, ∀ y, Denotes A i y ↔ s.view y = s.view x)
    (by change ℒₒᵣ-predicate[M] (fun i => ∃ x, ∀ y, Denotes A i y ↔ s.Same y x); definability) ?_ ?_ n
  · obtain ⟨x,hx⟩ := s.view_onto 0
    exact ⟨x,fun y => by rw [hx,s.denotes_zero a]⟩
  rintro i ⟨x,hx⟩
  obtain ⟨z,hz⟩ := s.view_onto (SetTheory.succ (s.view x))
  refine ⟨z,fun y => ?_⟩
  rw [hz,s.denotes_succ a]
  constructor
  · rintro ⟨w,hw,d,eq⟩
    rw [← (hx w).mp d,s.view_eq hw]
    exact eq
  intro h
  exact ⟨D.read x,D.read_name x,(hx _).mpr (s.view_eq (D.read_name x)),h⟩

/-- The canonical value is independent of the chosen representative. -/
def number (s : D.Presents R V) (a : D.Reads A R) (n : M) : V :=
  s.view (s.represents a n).choose

theorem denotes_iff (n x : M) : Denotes A n x ↔ s.view x = s.number a n :=
  (s.represents a n).choose_spec x

theorem number_zero : s.number a 0 = 0 := by
  obtain ⟨x,hx⟩ := s.view_onto (s.number a 0)
  exact hx.symm.trans ((s.denotes_zero a x).mp ((s.denotes_iff a _ _).mpr hx))

theorem number_succ (n : M) : s.number a (n+1) = SetTheory.succ (s.number a n) := by
  obtain ⟨x,hx⟩ := s.view_onto (s.number a (n+1))
  obtain ⟨y,hy,dy,eq⟩ := (s.denotes_succ a n x).mp ((s.denotes_iff a _ _).mpr hx)
  rw [← hx,eq,← (s.denotes_iff a _ _).mp dy,s.view_eq hy]

theorem application_iff (φ : SetTheorySemisentence 1) (n e : M) :
    A.sat e (application φ n) ↔ (V ⊧/![s.number a n] φ) := by
  have nil : s.tuple 0 e = ![] := Subsingleton.elim _ _
  rw [application,s.wrap_iff a (j := 0) φ,nil]
  constructor
  · rintro ⟨x,hx,h,t⟩
    rw [← (s.denotes_iff a _ _).mp h,s.view_eq hx]
    exact t
  intro h
  obtain ⟨x,hx,eq⟩ := s.onto (s.number a n)
  exact ⟨x,hx,(s.denotes_iff a n x).mpr ((s.view_eq hx).trans eq),by rw [eq]; exact h⟩

end Presents
end Names

end Cardinals.Triples.Selection
end
