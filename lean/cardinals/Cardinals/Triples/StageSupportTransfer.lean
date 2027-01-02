module

public import Cardinals.Triples.StageSupportTwins
public import Cardinals.Triples.SequenceReflectionLower

/-! Pull back a bounded triple support, and reflect a single assertion
with a variable ordinal level. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.StageSupport
open Iteration TwinRegions OrdinalRun
set_option maxHeartbeats 3000000

def Success {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    (R : V → V → V → Prop) (T : V → Prop) (n k : V) :=
  R n k k ∧ (∀ a ∈ k, ∃ y ∈ k, a ∈ y ∧ R n y y) ∧
    ∀ C : V, T C → Club k C → ∀ a ∈ k, ∃ y ∈ C, a ∈ y ∧ R n y y

section
variable {U W Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty W] [Nonempty Q] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
  {L : Twins.ClassOrder W} {M : Twins.ClassOrder Q}
  (cert : ∀ x : W, L.Certified x → M.Certified (i x))
include p cert

theorem pull {n k : W} (on' : IsOrdinal n) (ok : IsOrdinal k)
    (high : Certified M (i n) (i k) (i k)) : Certified L n k k := by
  obtain ⟨R,hit,supp⟩ := high
  obtain ⟨S,mem⟩ := p.pull_relation R (succ n) (succ k ×ˢ succ k)
  have test (l x d : W) := mem l ⟨x,d⟩ₖ
  simp only [p.map_pair,kpair_mem_iff] at test
  refine ⟨S,(test _ _ _).mpr ⟨⟨mem_succ_self _,mem_succ_self _,mem_succ_self _⟩,hit⟩,?_⟩
  intro l x d pair
  obtain ⟨⟨hl,hx,hd⟩,seen⟩ := (test _ _ _).mp pair
  obtain ⟨good,lower,advance⟩ := supp _ _ _ seen
  have ns : IsOrdinal (succ n) := inferInstance
  have ks : IsOrdinal (succ k) := inferInstance
  refine ⟨(L.through_iff _ _).mpr (p.transfer_diagonal cert (IsOrdinal.of_mem hx)
    ((M.through_iff _ _).mp good)),fun m hm => (test _ _ _).mpr
      ⟨⟨ns.transitive _ hl _ hm,hx,hx⟩,lower _ ((p.membership _ _).mpr hm)⟩,?_⟩
  intro b hb C c club
  obtain ⟨y,hy,byy,next⟩ := advance _ ((p.membership _ _).mpr hb) _ (cert _ c) (p.map_club club)
  obtain ⟨z,hz,rfl⟩ := p.initial _ hy
  exact ⟨z,hz,(p.membership _ _).mp byy,(test _ _ _).mpr
    ⟨⟨hl,ks.transitive _ hx _ (club.1 z hz),ks.transitive _ hd _ hb⟩,next⟩⟩

theorem success_at {n : W} (hn : n ∈ height w) :
    Success (Certified L) L.Certified n (height w) := by
  have hi := (p.membership _ _).mpr hn
  rw [← Higher.height_eq p] at hi
  have o := p.regions.ordinal
  have t := at_height M p.regions hi
  rw [Higher.height_eq p] at o t
  have on' := (mem_height.mp hn).2
  refine ⟨pull p cert on' ((Higher.ordinal_iff p _).mp o) t,?_,?_⟩
  · intro a ha
    have old := (p.membership _ _).mpr ha
    rw [← Higher.height_eq p] at old
    obtain ⟨y,hy,ay,hit⟩ := unbounded M p.regions hi old
    rw [Higher.height_eq p] at hy
    obtain ⟨z,hz,rfl⟩ := p.initial _ hy
    exact ⟨z,hz,(p.membership _ _).mp ay,pull p cert on' (mem_height.mp hz).2 hit⟩
  intro C c club a ha
  have lift := p.map_club club
  have old := (p.membership _ _).mpr ha
  rw [← Higher.height_eq p] at lift old
  obtain ⟨y,hy,ay,hit⟩ := meets M p.regions hi old (cert C c) lift
  obtain ⟨z,hz,rfl⟩ := p.initial _ hy
  exact ⟨z,hz,(p.membership _ _).mp ay,pull p cert on' (mem_height.mp (club.1 z hz)).2 hit⟩
end

def above (σ : SetTheorySemisentence 2) : SetTheorySemisentence 2 :=
  let T := SequenceReflection.cert σ
  let R := towerDef (SequenceReflection.through σ) T
  “n a. !IsOrdinal.dfn n → !IsOrdinal.dfn a → ∃ k, a ∈ k ∧ !R n k k ∧
    (∀ b ∈ k, ∃ y ∈ k, b ∈ y ∧ !R n y y) ∧
    ∀ C, !T C → !Club.dfn k C → ∀ b ∈ k, ∃ y ∈ C, b ∈ y ∧ !R n y y”

def assertion (σ : SetTheorySemisentence 2) : SetTheorySentence := ∀¹ ∀¹ (above σ)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] {σ : SetTheorySemisentence 2}

theorem above_iff (h : Functional V σ) (n a : V) :
    (V ⊧/![n,a] (above σ)) ↔ (IsOrdinal n → IsOrdinal a →
      ∃ k : V, a ∈ k ∧ Success (Certified h.sequenceOrder.order) h.sequenceOrder.order.Certified n k) := by
  simp [above,Success,Certified,Twins.ClassOrder.Certified]
  rfl

omit [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem assertion_iff (σ : SetTheorySemisentence 2) :
    (V↓[ℒₛₑₜ] ⊧ assertion σ) ↔ ∀ a n : V, V ⊧/![n,a] (above σ) := Iff.rfl

theorem consequence (h : UniformStep σ) : AmbientConsequence (assertion σ) := by
  intro U W Q _ _ _ _ _ _ _ _ _ j i w D p
  have eq : (U↓[ℒₛₑₜ] ⊧ assertion σ) ↔ (W↓[ℒₛₑₜ] ⊧ assertion σ) := by
    simpa [Matrix.empty_eq] using p.pair.elementary (assertion σ) ![]
  apply eq.mp
  apply (assertion_iff σ).mpr
  intro a n
  have step : (U ⊧/![n,a] (above σ)) ↔ (W ⊧/![j n,j a] (above σ)) := by
    simpa only [Function.comp_def, Matrix.comp_vecCons', Matrix.empty_eq] using
      p.pair.elementary (above σ) ![n,a]
  apply step.mpr
  apply (above_iff (h.functional W) _ _).mpr
  intro on' oa
  have cert := p.transfer_certified (h.functional W) (h.functional Q) (h.forward p)
  exact ⟨height w,mem_height.mpr ⟨(p.pair.code _).mpr ⟨a,rfl⟩,oa⟩,
    success_at p cert (mem_height.mpr ⟨(p.pair.code _).mpr ⟨n,rfl⟩,on'⟩)⟩

end Cardinals.Triples.StageSupport
end
