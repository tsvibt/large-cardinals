module

public import Cardinals.Triples.UltraClosure

/-! Internal well-foundedness. A source set without a minimal element
would give a descending chain indexed by the source's own ω. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open FFL.FirstOrder.SetTheory.NaturalNumberRec

namespace Cardinals.Triples.Huge

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I U k : V}

namespace Chain

def spec : Blueprint 2 where
  zero := “y x f. y = x”
  succ := f“y z i x f. !value.dfn f z = y”

def iteration : Construction V spec where
  zero v := v 0
  succ v _ z := value (v 1) z
  zero_defined := ⟨fun _ => by simp [spec]⟩
  succ_defined := ⟨fun _ => by simp [spec,eq_comm]⟩

theorem step_def (x f : V) : ℒₛₑₜ-function₁ iteration.result ![x,f] := by
  refine ⟨⟨spec.resultDef.emb/[#0,#1,&x,&f],?_⟩⟩
  intro v
  simp [iteration.result_defined (V := V).iff ![v 0,v 1,x,f]]

theorem descending (S : V) (ne : IsNonempty S) (R : V → V → Prop)
    (defR : ℒₛₑₜ-relation R) (pred : ∀ x ∈ S, ∃ y ∈ S, R y x) :
    ∃ F : V, ∀ i ∈ (ω : V), F ‘ i ∈ S ∧ R (F ‘ (succ i)) (F ‘ i) := by
  obtain ⟨x,hx⟩ := ne.nonempty
  obtain ⟨f,hf,p⟩ := bounded_choice S S (fun x y => R y x) (by definability) pred
  let g := iteration.result ![x,f]
  have d : ℒₛₑₜ-function₁ g := step_def _ _
  have step (i : V) (hi : i ∈ (ω : V)) : g (succ i) = f ‘ (g i) :=
    iteration.result_succ ![x,f] hi
  have mem : ∀ i ∈ (ω : V), g i ∈ S := by
    refine naturalNumber_induction (fun i => g i ∈ S) (by definability) ?_ ?_
    · simpa [g,iteration] using hx
    · intro i hi m
      rw [step _ hi]
      exact range_subset_of_mem_function hf _ (value_mem_range hf m)
  obtain ⟨F,hF⟩ := Graph.exists_of_def ω g d
  refine ⟨F.code,fun i hi => ?_⟩
  change F.read i ∈ S ∧ R (F.read (succ i)) (F.read i)
  rw [hF _ hi,hF _ (ω_succ_closed hi),step _ hi]
  exact ⟨mem i hi,p _ (mem i hi)⟩

end Chain

/-- Membership modulo U on source codes, before taking the quotient. -/
def Below (U f g : V) : Prop := Large U (fun i => f ‘ i ∈ g ‘ i)

instance below_def (U : V) : ℒₛₑₜ-relation (Below U) := by
  unfold Below Large
  definability

/-- Every nonempty internal set of codes has a minimal member.
The conclusion uses internal sets throughout. -/
theorem Ultra.wf (h : Ultra I U) (comp : CompleteAt I U k) (hw : ω ∈ k) :
    IsWellFoundedRel (fun _ => True) (Below U) := by
  constructor
  intro S _ ne
  by_contra bad
  have pred (x : V) (hx : x ∈ S) : ∃ y ∈ S, Below U y x := by
    by_contra p
    exact bad ⟨x,hx,fun y hy h => p ⟨y,hy,h⟩⟩
  obtain ⟨F,hF⟩ := Chain.descending S ne _ (below_def U) pred
  exact h.no_descent comp hw F (fun a ha => (hF a ha).2)

end Cardinals.Triples.Huge
end
