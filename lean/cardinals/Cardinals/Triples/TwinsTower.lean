module

public import Cardinals.Triples.TwinsMahlo

/-!
# Iteration of the certified club test through the smaller height
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Twins
open Cardinals.Triples.Iteration

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {κ μ α p f C : V}

namespace ClassOrder
variable (L : ClassOrder V)

/-- Reflection at clubs with one more ordinal in the definition of the
class to meet. -/
theorem reflects_at (h : Twins κ μ) (hm : κ ∈ μ) (hp : p ∈ κ)
    (χ : SetTheorySemisentence 2) (hx : V ⊧/![κ,p] χ)
    (c : L.Certified C) (club : Club κ C) :
    ∃ i ∈ C, V ⊧/![i,p] χ := by
  by_contra bad
  let ψ : SetTheorySemisentence 3 :=
    “k p D. !Club.dfn k D ∧ ∀ i ∈ D, ¬ !χ i p”
  have test (D : V) : (V ⊧/![κ,p,D] ψ) ↔ Club κ D ∧ ∀ i ∈ D, ¬(V ⊧/![i,p] χ) := by
    simp [ψ]
  obtain ⟨D,_,hd,φ,defn⟩ := L.select (κ := κ) (p := p) ψ
    ⟨C,c,(test C).mpr ⟨club,fun i hi hiχ => bad ⟨i,hi,hiχ⟩⟩⟩
  have step := h.one “k p. ∃ z, !φ k p z ∧ !ψ k p z” hp
  simp at step
  obtain ⟨E,he,yes⟩ := step.mp ⟨D,(defn D).mpr rfl,hd⟩
  obtain ⟨ce,no⟩ : Club μ E ∧ ∀ i ∈ E, ¬(V ⊧/![i,p] χ) := by
    simpa [ψ] using yes
  have cof : Cofinal κ E := by
    intro i hi
    obtain ⟨j,hj,ij,jd⟩ := (test D).mp hd |>.1.2.1 i hi
    have point := h.two “k p j. ∀ z, !φ k p z → j ∈ z” hp hj
    simp at point
    exact ⟨j,hj,ij,point.mp (fun u hu => (defn u).mp hu ▸ jd) E he⟩
  exact no κ (ce.2.2 κ hm ⟨p,hp⟩ cof) hx

/-- A supporting relation. A pair (k,a) requires goodness of k and,
for every earlier index b, a hit above b on every certified club in k
by another pair at index b. -/
def Supports (R : V) :=
  ∀ x a : V, ⟨x,a⟩ₖ ∈ R → L.Good x ∧
    ∀ b ∈ a, ∀ C : V, L.Certified C → Club x C → ∃ y ∈ C, b ∈ y ∧ ⟨y,b⟩ₖ ∈ R

def Through (κ α : V) := ∃ R : V, ⟨κ,α⟩ₖ ∈ R ∧ L.Supports R

def throughDef : SetTheorySemisentence 2 :=
  f“k a. ∃ R, !kpair.dfn k a ∈ R ∧
    ∀ x d, !kpair.dfn x d ∈ R → !L.goodDef x ∧
      ∀ b ∈ d, ∀ C, !L.cert C → !Club.dfn x C →
        ∃ y ∈ C, b ∈ y ∧ !kpair.dfn y b ∈ R”

@[simp] theorem through_iff (κ α : V) :
    (V ⊧/![κ,α] L.throughDef) ↔ L.Through κ α := by
  simp [throughDef,Through,Supports,Certified]

instance through_defined : ℒₛₑₜ-relation[V] L.Through via L.throughDef :=
  ⟨fun v => by rw [Matrix.fun_eq_vec_two v]; exact L.through_iff (v 0) (v 1)⟩

instance through_definable : ℒₛₑₜ-relation[V] L.Through :=
  L.through_defined.to_definable

/-- Combine all earlier supporting relations by Separation on a bounded
rectangle. This avoids selecting one witness for each club. -/
theorem unfold_through [ok : IsOrdinal κ] [oa : IsOrdinal α] :
    L.Through κ α ↔ L.Good κ ∧
      ∀ b ∈ α, ∀ C : V, L.Certified C → Club κ C → ∃ y ∈ C, b ∈ y ∧ L.Through y b := by
  constructor
  · rintro ⟨R,mem,support⟩
    obtain ⟨good,step⟩ := support κ α mem
    refine ⟨good,fun b hb C c club => ?_⟩
    obtain ⟨y,hy,byy,hit⟩ := step b hb C c club
    exact ⟨y,hy,byy,R,hit,support⟩
  rintro ⟨good,step⟩
  obtain ⟨S,mem⟩ := separation_exists (κ ×ˢ α)
    (fun z => ∃ x a, z = ⟨x,a⟩ₖ ∧ L.Through x a) (by definability)
  let R : V := insert ⟨κ,α⟩ₖ S
  have load (x a : V) (hx : x ∈ κ) (ha : a ∈ α) (good : L.Through x a) :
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

/-- The obstruction test iterates through every ordinal below κ, and
through κ itself. The induction is inside the ambient model. -/
theorem diagonal [ord : IsOrdinal κ] (h : Twins κ μ) (sub : WithSubsets κ μ)
    (hm : κ ∈ μ) (large : ω ∈ κ) : L.Through κ κ := by
  have advance (a : V) [IsOrdinal a] (bound : a ⊆ κ)
      (ih : ∀ b ∈ a, L.Through κ b) : L.Through κ a := by
    refine L.unfold_through.mpr ⟨L.good h sub hm large,fun b hb C c club => ?_⟩
    let χ : SetTheorySemisentence 2 := “y b. b ∈ y ∧ !L.throughDef y b”
    have χ_iff (y : V) : (V ⊧/![y,b] χ) ↔ b ∈ y ∧ L.Through y b := by simp [χ]
    have hit := (χ_iff κ).mpr ⟨bound b hb,ih b hb⟩
    obtain ⟨y,hy,yes⟩ := L.reflects_at h hm (bound b hb) χ hit c club
    exact ⟨y,hy,(χ_iff y).mp yes⟩
  apply advance κ (fun _ h => h)
  intro a ha
  by_contra bad
  obtain ⟨D,mem⟩ := separation_exists κ (fun b => ¬ L.Through κ b) (by definability)
  have : IsNonempty D := ⟨a,(mem a).mpr ⟨ha,bad⟩⟩
  obtain ⟨b,hb,minimal⟩ := foundation D
  obtain ⟨bk,no⟩ := (mem b).mp hb
  have : IsOrdinal b := IsOrdinal.of_mem bk
  have small := ord.transitive b bk
  refine no (advance b small ?_)
  intro x hx
  by_contra fail
  exact minimal x ((mem x).mpr ⟨small x hx,fail⟩) hx

end ClassOrder
end Cardinals.Twins
end
