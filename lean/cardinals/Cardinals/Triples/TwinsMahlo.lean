module

public import Cardinals.Triples.TwinsSubsets
public import Cardinals.Triples.TwinsOrder

/-!
# The obstruction argument for definably well-ordered classes
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Twins
open Cardinals.Triples.Iteration

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {κ μ α p f C : V}

namespace ClassOrder
variable (L : ClassOrder V)

/-- The two failure tests are evaluated in the ambient model. -/
def UnboundedMap (κ α f : V) :=
  f ∈ κ ^ α ∧ ¬ ∃ d ∈ κ, ∀ i ∈ α, f ‘ i ∈ d

def mapTest : SetTheorySemisentence 3 :=
  f“k a f. f ∈ !function.dfn k a ∧ ¬ (∃ d ∈ k, ∀ i ∈ a, !value.dfn f i ∈ d)”

def Injection (κ α f : V) :=
  f ∈ ℘ α ^ κ ∧ Injective f

def injTest : SetTheorySemisentence 3 :=
  f“k a f. f ∈ !function.dfn (!power.dfn a) k ∧ !Injective.dfn f”

@[simp] theorem map_iff (κ α f : V) :
    (V ⊧/![κ,α,f] mapTest) ↔ UnboundedMap κ α f := by
  simp [mapTest,UnboundedMap]

@[simp] theorem inj_iff (κ α f : V) :
    (V ⊧/![κ,α,f] injTest) ↔ Injection κ α f := by
  simp [injTest,Injection]

theorem regular [IsOrdinal κ] (h : Twins κ μ) (hm : κ ∈ μ) (ha : α ∈ κ)
    (cf : L.Certified f) : ¬ UnboundedMap κ α f := by
  intro bad
  obtain ⟨g,_,ob,chosen⟩ := L.select (κ := κ) (p := α) mapTest ⟨f,cf,(map_iff _ _ _).mpr bad⟩
  obtain ⟨map,ng⟩ := (map_iff _ _ _).mp ob
  exact ng (h.bounded hm ha ha chosen map)

theorem strong_limit [IsOrdinal κ] (h : Twins κ μ) (sub : WithSubsets κ μ)
    (hm : κ ∈ μ) (ha : α ∈ κ) (cf : L.Certified f) : ¬ Injection κ α f := by
  intro bad
  obtain ⟨g,_,ob,chosen⟩ := L.select (κ := κ) (p := α) injTest ⟨f,cf,(inj_iff _ _ _).mpr bad⟩
  obtain ⟨map,inj⟩ := (inj_iff _ _ _).mp ob
  exact h.no_injection sub hm ha chosen map inj

/-- Every certified club hits every parameter-free ambient formula holding
of κ. It suffices that *some* certified counterexample exists to choose a
possibly different, uniquely specified counterexample. -/
theorem reflects (h : Twins κ μ) (hm : κ ∈ μ) (ne : IsNonempty κ)
    (χ : SetTheorySemisentence 1) (hx : V ⊧/![κ] χ)
    (c : L.Certified C) (club : Club κ C) :
    ∃ i ∈ C, V ⊧/![i] χ := by
  by_contra bad
  obtain ⟨p,hp⟩ := ne.nonempty
  let ψ : SetTheorySemisentence 3 :=
    “k p D. !Club.dfn k D ∧ ∀ i ∈ D, ¬ !χ i”
  have test (D : V) : (V ⊧/![κ,p,D] ψ) ↔ Club κ D ∧ ∀ i ∈ D, ¬(V ⊧/![i] χ) := by
    simp [ψ]
  obtain ⟨D,_,hd,chosen⟩ := L.select (κ := κ) (p := p) ψ
    ⟨C,c,(test C).mpr ⟨club,fun i hi hiχ => bad ⟨i,hi,hiχ⟩⟩⟩
  obtain ⟨cd,no⟩ := (test D).mp hd
  obtain ⟨i,hi,yes⟩ := h.club_meets hm hp chosen cd χ hx
  exact no i hi yes

/-- This avoids certified obstructions. It does not assert full ambient
regularity or impose Choice on the ambient model. -/
def Good (κ : V) : Prop :=
  IsOrdinal κ ∧ ω ∈ κ ∧ ∀ α ∈ κ, ∀ f : V, L.Certified f →
    (¬ UnboundedMap κ α f) ∧ (¬ Injection κ α f)

def goodDef : SetTheorySemisentence 1 :=
  f“k. !IsOrdinal.dfn k ∧ !isω ∈ k ∧ ∀ a ∈ k, ∀ f,
    !L.cert f → ¬ !mapTest k a f ∧ ¬ !injTest k a f”

@[simp] theorem good_iff (κ : V) :
    (V ⊧/![κ] L.goodDef) ↔ L.Good κ := by
  simp [goodDef,Good,Certified]

theorem good [ord : IsOrdinal κ] (h : Twins κ μ) (sub : WithSubsets κ μ)
    (hm : κ ∈ μ) (large : ω ∈ κ) : L.Good κ :=
  ⟨ord,large,fun _ ha _ cf => ⟨L.regular h hm ha cf,L.strong_limit h sub hm ha cf⟩⟩

/-- The first Mahlo step, stated wholly in terms of ambient obstruction
tests and clubs in the designated class. -/
theorem mahlo [IsOrdinal κ] (h : Twins κ μ) (sub : WithSubsets κ μ)
    (hm : κ ∈ μ) (large : ω ∈ κ) :
    L.Good κ ∧ ∀ D : V, L.Certified D → Club κ D → ∃ i ∈ D, L.Good i := by
  have ok := L.good h sub hm large
  refine ⟨ok,fun D cd club => ?_⟩
  obtain ⟨i,hi,yes⟩ := L.reflects h hm ⟨ω,large⟩ L.goodDef ((L.good_iff κ).mpr ok) cd club
  exact ⟨i,hi,(L.good_iff i).mp yes⟩

end ClassOrder

end Cardinals.Twins
end
