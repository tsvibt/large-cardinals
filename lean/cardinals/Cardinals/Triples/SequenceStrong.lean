module

public import Cardinals.Triples.Positive

/-! Iteration from strong inaccessibility using every club in the universe. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open Iteration

set_option maxHeartbeats 2000000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {κ α : V}

/-- Each pair requires a strongly inaccessible cardinal. For each
earlier index and each club, another pair in the relation witnesses
the corresponding hit above that index. -/
def StrongSupports (R : V) :=
  ∀ x a : V, ⟨x,a⟩ₖ ∈ R → Inaccessible x ∧
    ∀ b ∈ a, ∀ C : V, Club x C → ∃ y ∈ C, b ∈ y ∧ ⟨y,b⟩ₖ ∈ R

def StrongThrough (κ α : V) := ∃ R : V, ⟨κ,α⟩ₖ ∈ R ∧ StrongSupports R

def strongThroughDef : SetTheorySemisentence 2 :=
  f“k a. ∃ R, !kpair.dfn k a ∈ R ∧
    ∀ x d, !kpair.dfn x d ∈ R → !Inaccessible.dfn x ∧
      ∀ b ∈ d, ∀ C, !Club.dfn x C →
        ∃ y ∈ C, b ∈ y ∧ !kpair.dfn y b ∈ R”

@[simp] theorem strongThrough_iff (κ α : V) :
    (V ⊧/![κ,α] strongThroughDef) ↔ StrongThrough κ α := by
  simp [strongThroughDef,StrongThrough,StrongSupports]

instance strongThrough_defined : ℒₛₑₜ-relation[V] StrongThrough via strongThroughDef :=
  ⟨fun v => by rw [Matrix.fun_eq_vec_two v]; exact strongThrough_iff (v 0) (v 1)⟩

instance strongThrough_definable : ℒₛₑₜ-relation[V] StrongThrough :=
  strongThrough_defined.to_definable

/-- Combine all earlier supporting relations by Separation on a bounded
rectangle. This avoids selecting one witness for each club. -/
theorem unfold_strongThrough [ok : IsOrdinal κ] [oa : IsOrdinal α] :
    StrongThrough κ α ↔ Inaccessible κ ∧
      ∀ b ∈ α, ∀ C : V, Club κ C → ∃ y ∈ C, b ∈ y ∧ StrongThrough y b := by
  constructor
  · rintro ⟨R,mem,support⟩
    obtain ⟨good,step⟩ := support κ α mem
    refine ⟨good,fun b hb C club => ?_⟩
    obtain ⟨y,hy,byy,hit⟩ := step b hb C club
    exact ⟨y,hy,byy,R,hit,support⟩
  rintro ⟨good,step⟩
  obtain ⟨S,mem⟩ := separation_exists (κ ×ˢ α)
    (fun z => ∃ x a, z = ⟨x,a⟩ₖ ∧ StrongThrough x a) (by definability)
  let R : V := insert ⟨κ,α⟩ₖ S
  have load (x a : V) (hx : x ∈ κ) (ha : a ∈ α) (good : StrongThrough x a) :
      ⟨x,a⟩ₖ ∈ R :=
    mem_insert.mpr (.inr ((mem _).mpr ⟨kpair_mem_iff.mpr ⟨hx,ha⟩,x,a,rfl,good⟩))
  refine ⟨R,mem_insert.mpr (.inl rfl),?_⟩
  intro x a pair
  rcases mem_insert.mp pair with top | rest
  · obtain ⟨rfl,rfl⟩ := kpair_iff.mp top
    refine ⟨good,fun b hb C club => ?_⟩
    obtain ⟨y,hy,byy,old⟩ := step b hb C club
    exact ⟨y,hy,byy,load y b (club.1 y hy) hb old⟩
  obtain ⟨bound,u,v,eq,T,hit,support⟩ := (mem _).mp rest
  obtain ⟨rfl,rfl⟩ := kpair_iff.mp eq
  obtain ⟨hx,ha⟩ := kpair_mem_iff.mp bound
  obtain ⟨gx,move⟩ := support x a hit
  refine ⟨gx,fun b hb C club => ?_⟩
  obtain ⟨y,hy,byy,memT⟩ := move b hb C club
  exact ⟨y,hy,byy,load y b (ok.transitive x hx y (club.1 y hy))
    (oa.transitive a ha b hb) ⟨T,memT,support⟩⟩


theorem StrongThrough.inaccessible (h : StrongThrough κ α) : Inaccessible κ := by
  obtain ⟨R,p,s⟩ := h
  exact (s _ _ p).1

end Cardinals.Triples.Construct
end
