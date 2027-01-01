module

public import Cardinals.Triples.TwinsRegions

/-! A support construction parameterized by a binary base formula
(evaluated on the diagonal) and a unary club filter. -/
@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Iteration
open Twins
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {κ μ α : V} (P : SetTheorySemisentence 2) (T : SetTheorySemisentence 1)

/-- A supporting relation. A pair (k,a) requires the diagonal base test P(k,k) and,
for every earlier index b, a hit above b on every certified club in k
by another pair at index b. -/
def Supports (R : V) :=
  ∀ x a : V, ⟨x,a⟩ₖ ∈ R → (V ⊧/![x,x] P) ∧
    ∀ b ∈ a, ∀ C : V, (V ⊧/![C] T) → Club x C → ∃ y ∈ C, b ∈ y ∧ ⟨y,b⟩ₖ ∈ R

def Through (κ α : V) := ∃ R : V, ⟨κ,α⟩ₖ ∈ R ∧ Supports P T R

def throughDef : SetTheorySemisentence 2 :=
  f“k a. ∃ R, !kpair.dfn k a ∈ R ∧
    ∀ x d, !kpair.dfn x d ∈ R → !P x x ∧
      ∀ b ∈ d, ∀ C, !T C → !Club.dfn x C →
        ∃ y ∈ C, b ∈ y ∧ !kpair.dfn y b ∈ R”

@[simp] theorem through_iff (κ α : V) :
    (V ⊧/![κ,α] (throughDef P T)) ↔ Through P T κ α := by
  simp [throughDef,Through,Supports]

instance through_defined : ℒₛₑₜ-relation[V] (Through P T) via (throughDef P T) :=
  ⟨fun v => by rw [Matrix.fun_eq_vec_two v]; exact through_iff P T (v 0) (v 1)⟩

instance through_definable : ℒₛₑₜ-relation[V] (Through P T) :=
  (through_defined P T).to_definable

/-- Combine all earlier supporting relations by Separation on a bounded
rectangle. This avoids selecting one witness for each club. -/
theorem unfold_through [ok : IsOrdinal κ] [oa : IsOrdinal α] :
    Through P T κ α ↔ (V ⊧/![κ,κ] P) ∧
      ∀ b ∈ α, ∀ C : V, (V ⊧/![C] T) → Club κ C → ∃ y ∈ C, b ∈ y ∧ Through P T y b := by
  constructor
  · rintro ⟨R,mem,support⟩
    obtain ⟨good,step⟩ := support κ α mem
    refine ⟨good,fun b hb C c club => ?_⟩
    obtain ⟨y,hy,byy,hit⟩ := step b hb C c club
    exact ⟨y,hy,byy,R,hit,support⟩
  rintro ⟨good,step⟩
  obtain ⟨S,mem⟩ := separation_exists (κ ×ˢ α)
    (fun z => ∃ x a, z = ⟨x,a⟩ₖ ∧ Through P T x a) (by definability)
  let R : V := insert ⟨κ,α⟩ₖ S
  have load (x a : V) (hx : x ∈ κ) (ha : a ∈ α) (good : Through P T x a) :
      ⟨x,a⟩ₖ ∈ R :=
    mem_insert.mpr (.inr ((mem _).mpr ⟨kpair_mem_iff.mpr ⟨hx,ha⟩,x,a,rfl,good⟩))
  refine ⟨R,mem_insert.mpr (.inl rfl),?_⟩
  intro x a pair
  rcases mem_insert.mp pair with top | rest
  · obtain ⟨rfl,rfl⟩ := kpair_iff.mp top
    refine ⟨good,fun b hb C c club => ?_⟩
    obtain ⟨y,hy,byy,old⟩ := step b hb C c club
    exact ⟨y,hy,byy,load y b (club.1 y hy) hb old⟩
  obtain ⟨bound,u,v,eq,T,hit,support⟩ := (mem _).mp rest
  obtain ⟨rfl,rfl⟩ := kpair_iff.mp eq
  obtain ⟨hx,ha⟩ := kpair_mem_iff.mp bound
  obtain ⟨gx,move⟩ := support x a hit
  refine ⟨gx,fun b hb C c club => ?_⟩
  obtain ⟨y,hy,byy,memT⟩ := move b hb C c club
  exact ⟨y,hy,byy,load y b (ok.transitive x hx y (club.1 y hy))
    (oa.transitive a ha b hb) ⟨T,memT,support⟩⟩

theorem reflect_iteration (L : Twins.ClassOrder V) [ord : IsOrdinal κ] (h : Twins κ μ)
    (hm : κ ∈ μ) (base : V ⊧/![κ,κ] P) : Through P L.cert κ κ := by
  have advance (a : V) [IsOrdinal a] (bound : a ⊆ κ)
      (ih : ∀ b ∈ a, Through P L.cert κ b) : Through P L.cert κ a := by
    refine (unfold_through P L.cert).mpr ⟨base,fun b hb C c club => ?_⟩
    let χ : SetTheorySemisentence 2 := “y b. b ∈ y ∧ !(throughDef P L.cert) y b”
    have χ_iff (y : V) : (V ⊧/![y,b] χ) ↔ b ∈ y ∧ Through P L.cert y b := by simp [χ]
    have hit := (χ_iff κ).mpr ⟨bound b hb,ih b hb⟩
    obtain ⟨y,hy,yes⟩ := L.reflects_at h hm (bound b hb) χ hit c club
    exact ⟨y,hy,(χ_iff y).mp yes⟩
  apply advance κ (fun _ h => h)
  intro a ha
  by_contra bad
  obtain ⟨D,mem⟩ := separation_exists κ (fun b => ¬ Through P L.cert κ b) (by definability)
  have : IsNonempty D := ⟨a,(mem a).mpr ⟨ha,bad⟩⟩
  obtain ⟨b,hb,minimal⟩ := foundation D
  obtain ⟨bk,no⟩ := (mem b).mp hb
  have : IsOrdinal b := IsOrdinal.of_mem bk
  have small := ord.transitive b bk
  refine no (advance b small ?_)
  intro x hx
  by_contra fail
  exact minimal x ((mem x).mpr ⟨small x hx,fail⟩) hx

abbrev Second (L : Twins.ClassOrder V) : V → V → Prop := Through L.throughDef L.cert

theorem Second.base {L : Twins.ClassOrder V} (h : Second L κ α) : L.Through κ κ := by
  obtain ⟨R,p,s⟩ := h
  exact (L.through_iff _ _).mp (s _ _ p).1

end Cardinals.Triples.Iteration

namespace Cardinals.Triples.TwinRegions
open Cardinals.Triples.Iteration

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {κ μ α p f C : V}

variable {A D : V} (h : TwinRegions A D)
include h

theorem second_height (L : Twins.ClassOrder V) : Second L (height A) (height A) := by
  have := h.ordinal
  exact reflect_iteration L.throughDef L h.indiscernible h.lt
    ((L.through_iff _ _).mpr (h.through_height L))

/-- The diagonal test itself holds unboundedly often below the smaller
height. No closure assumption on the certified class is needed. -/
theorem unbounded_second (L : Twins.ClassOrder V) :
    ∀ a ∈ height A, ∃ i ∈ height A, a ∈ i ∧ Second L i i := by
  intro a ha
  have step := h.indiscernible.one “k a. ∃ i ∈ k, a ∈ i ∧ !(Iteration.throughDef L.throughDef L.cert) i i” ha
  simp [-mem_height] at step
  exact step.mpr ⟨_,h.lt,ha,h.second_height L⟩

/-- Moreover each certified club contains a point satisfying the diagonal
test, and such a point can be taken above any given old ordinal. -/
theorem club_second (L : Twins.ClassOrder V) (c : L.Certified C) (club : Club (height A) C) :
    ∀ a ∈ height A, ∃ i ∈ C, a ∈ i ∧ Second L i i := by
  intro a ha
  let χ : SetTheorySemisentence 2 := “i a. a ∈ i ∧ !(Iteration.throughDef L.throughDef L.cert) i i”
  have χ_iff (i : V) : (V ⊧/![i,a] χ) ↔ a ∈ i ∧ Second L i i := by simp [χ]
  obtain ⟨i,hi,yes⟩ := L.reflects_at h.indiscernible h.lt ha χ
    ((χ_iff _).mpr ⟨ha,h.second_height L⟩) c club
  exact ⟨i,hi,(χ_iff i).mp yes⟩

end Cardinals.Triples.TwinRegions
end
