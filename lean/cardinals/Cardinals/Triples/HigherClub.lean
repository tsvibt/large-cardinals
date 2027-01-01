module

public import Cardinals.Triples.HigherReturn

/-! Reflect over clubs defined by higher-order predicates. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

namespace Higher
open CodedPair TwinRegions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- At height κ the candidate club consists of ordinals i below κ
satisfying R(A,p,i,i). No coding of the club in A is required. -/
def Cof (R : SetTheorySemisentence 4) (A p k : V) :=
  ∀ i ∈ k, ∃ j ∈ k, i ∈ j ∧ V ⊧/![A,p,j,j] R

def Closed (R : SetTheorySemisentence 4) (A p : V) :=
  ∀ d ∈ height A, (∃ i, i ∈ d) → Cof R A p d → V ⊧/![A,p,d,d] R

def heightDef : SetTheorySemisentence 2 :=
  “k A. ∀ y, y ∈ k ↔ y ∈ A ∧ !IsOrdinal.dfn y”

def cofDef (R : SetTheorySemisentence 4) : SetTheorySemisentence 3 :=
  “A p k. ∀ i ∈ k, ∃ j ∈ k, i ∈ j ∧ !R A p j j”

def closedDef (R : SetTheorySemisentence 4) : SetTheorySemisentence 2 :=
  “A p. ∀ d ∈ A, !IsOrdinal.dfn d → (∃ x, x ∈ d) → !(cofDef R) A p d → !R A p d d”

@[simp] theorem heightDef_iff (k a : V) :
    (V ⊧/![k,a] heightDef) ↔ k = height a := by simp [heightDef,SetTheory.mem_ext_iff]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
@[simp] theorem cof_iff (R : SetTheorySemisentence 4) (a p k : V) :
    (V ⊧/![a,p,k] (cofDef R)) ↔ Cof R a p k := by simp [cofDef,Cof]

@[simp] theorem closed_iff (R : SetTheorySemisentence 4) (a p : V) :
    (V ⊧/![a,p] (closedDef R)) ↔ Closed R a p := by simp [closedDef,Closed]

/-- Reflect a level along the specific club defined by q and parameter p. -/
def meets (qs : List Query) (P : SetTheorySemisentence 1) (q : Query) :
    SetTheorySemisentence 1 :=
  “a. ∀ p ∈ a, !(closedDef q.form) a p → (∃ k, !heightDef k a ∧ !(cofDef q.form) a p k) →
    ∃ b ∈ a, p ∈ b ∧ !(within P) b a ∧ !(same qs) b a ∧
      ∃ t, !heightDef t b ∧ !q.form a p t t”

theorem meets_iff (qs : List Query) (P : SetTheorySemisentence 1) (q : Query) (a : V) :
    (V ⊧/![a] (meets qs P q)) ↔
      ∀ p ∈ a, Closed q.form a p → Cof q.form a p (height a) →
        ∃ b ∈ a, p ∈ b ∧ (V ⊧/![b,a] (within P)) ∧ Match qs b a ∧
          (V ⊧/![a,p,height b,height b] q.form) := by
  simp [meets]

theorem meet_outer {A D : V} (h : TwinRegions A D) (qs : List Query)
    (P : SetTheorySemisentence 1) (hit : V ⊧/![A,D] (within P)) (q : Query) :
    V ⊧/![A] (meets qs P q) := by
  apply (meets_iff qs P q A).mpr
  intro p hp closed cof
  have closedD := (closed_iff q.form D p).mp
    ((h.twins.one (closedDef q.form) hp).mp ((closed_iff _ A p).mpr closed))
  have cofD : Cof q.form D p (height A) := by
    intro x hx
    obtain ⟨y,hy,xy,yes⟩ := cof x hx
    have oy := (mem_height.mp hy).1
    exact ⟨y,hy,xy,(h.twins.three q.form hp oy oy).mp yes⟩
  have atK := closedD _ h.lt ⟨ω,h.omega_mem⟩ cofD
  have cmp := h.twins.one
    “a p. ∃ b ∈ a, p ∈ b ∧ !(within P) b a ∧ !(same qs) b a ∧
      ∃ t, !heightDef t b ∧ !q.form a p t t” hp
  simp at cmp
  exact cmp.mpr ⟨A,h.below,hp,hit,fun r _ _ u _ x _ y => h.twins.three r.form u x y,atK⟩
end Higher

end Cardinals.Triples
end
