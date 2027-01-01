module

public import Cardinals.Triples.TreeBound
public import Foundation.FirstOrder.SetTheory.Recursion

/-! The width recursion for P(E,s,x). At width s the history E contains
precisely the previously constructed families. The step uses the unique
set of hereditarily legal raw trees for this history. All graphs, including
restrictions of the history, are actual sets in the membership model. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open FFL.FirstOrder.SetTheory.Replacement

namespace Cardinals.Triples.Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I s E L : V}

/-- The internal graph of F with domain s. -/
def history (F : V → V) (dF : ℒₛₑₜ-function₁ F) (s : V) : V :=
  repl (fun i => ⟨i,F i⟩ₖ) (by definability) s

section History
variable (F : V → V) (dF : ℒₛₑₜ-function₁ F)

theorem mem_history {p : V} :
    p ∈ history F dF s ↔ ∃ i ∈ s, p = ⟨i,F i⟩ₖ := repl_spec _

theorem pair_history {i y : V} :
    ⟨i,y⟩ₖ ∈ history F dF s ↔ i ∈ s ∧ y = F i := by
  simp [mem_history]

theorem history_domain (s : V) : domain (history F dF s) = s := by
  ext i
  simp [mem_domain_iff,pair_history]

theorem history_function (s : V) : IsFunction (history F dF s) := by
  apply isFunction_iff.mpr
  rw [history_domain]
  apply mem_function.intro
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := (mem_history _ _).mp hp
    exact kpair_mem_iff.mpr ⟨hi,mem_range_of_kpair_mem hp⟩
  · intro i hi
    exact ⟨F i,(pair_history _ _).mpr ⟨hi,rfl⟩,fun _ h => ((pair_history _ _).mp h).2⟩

theorem history_value {i : V} (hi : i ∈ s) : (history F dF s) ‘ i = F i :=
  Huge.value_eq (isFunction_iff.mp (history_function F dF s)) ((pair_history _ _).mpr ⟨hi,rfl⟩)

theorem history_restrict (sub : s ⊆ I) : (history F dF I) ↾ s = history F dF s := by
  ext p
  rw [mem_restrict_iff,mem_history,mem_history]
  constructor
  · rintro ⟨⟨i,_,rfl⟩,j,hj,y,eq⟩
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp eq
    exact ⟨i,hj,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,sub _ hi,rfl⟩,i,hi,_,rfl⟩

end History

variable (P : V → V → V → Prop) (dP : ℒₛₑₜ-relation₃ P)

/-- The local fixed point for one history and width. -/
def Stage (E s L : V) : Prop := ∀ x, x ∈ L ↔ Admit s E (P E s) L x

include dP in
theorem stage_def : ℒₛₑₜ-relation₃ (Stage P) := by
  unfold Stage Admit
  definability

include dP in
theorem stage_unique (E s : V) : ∃! L, Stage P E s L :=
  legal_family s E (P E s) (by definability)

/-- The next width is the domain of the history supplied by recursion. -/
def nextWidth (E : V) : V := Classical.choose! (stage_unique P dP E (domain E))

theorem nextWidth_iff (E L : V) :
    L = nextWidth P dP E ↔ Stage P E (domain E) L :=
  Classical.choose!_eq_iff_right _

theorem nextWidth_def : ℒₛₑₜ-function₁ nextWidth P dP := by
  have d := stage_def P dP
  have r : ℒₛₑₜ-relation (fun L E => Stage P E (domain E) L) := by definability
  exact Language.Definable.of_iff r (fun _ => nextWidth_iff _ _ _ _)

def widths : V → V := transfiniteRec _ (nextWidth_def P dP)

instance widths_def : ℒₛₑₜ-function₁ widths P dP :=
  transfiniteRec_definable _

/-- Full definable hierarchy, specialized at any internal ordinal. -/
theorem widths_spec (s : V) (hs : IsOrdinal s) :
    Stage P (history (widths P dP) (widths_def P dP) s) s (widths P dP s) := by
  let F := widths P dP
  let E := history F (widths_def P dP) s
  have eq : F s = nextWidth P dP E :=
    transfiniteRec_spec _ (nextWidth_def P dP) ⟨s,hs⟩
  have f := (nextWidth_iff P dP E (F s)).mp eq
  have dom : domain E = s := history_domain _ _ _
  rwa [dom] at f

include dP in
theorem width_recursion :
    ∃ F : V → V, ∃ dF : ℒₛₑₜ-function₁ F, ∀ s, IsOrdinal s →
      let E := history F dF s
      ∀ x, x ∈ F s ↔ Admit s E (P E s) (F s) x :=
  ⟨_,widths_def P dP,widths_spec P dP⟩

/-- Set-coded restriction of the recursion, expressed without mentioning
the global class function. -/
def WidthsOn (I E : V) : Prop :=
  IsFunction E ∧ domain E = I ∧ ∀ s ∈ I, Stage P (E ↾ s) s (E ‘ s)

include dP in
theorem widthsOn_def : ℒₛₑₜ-relation (WidthsOn P) := by
  have d := stage_def P dP
  unfold WidthsOn
  definability

theorem widths_on (I : V) (ord : IsOrdinal I) :
    WidthsOn P I (history (widths P dP) (widths_def P dP) I) := by
  refine ⟨history_function _ _ _,history_domain _ _ _,?_⟩
  intro s hs
  rw [history_restrict _ _ (ord.toIsTransitive.transitive s hs),history_value _ _ hs]
  exact widths_spec P dP s (ord.of_mem hs)


include dP in
/-- The graph on any ordinal initial segment satisfies exactly the
constructor equation with its own restriction as the lower history. -/
theorem width_graph (I : V) (ord : IsOrdinal I) :
    ∃ E : V, IsFunction E ∧ domain E = I ∧ ∀ s ∈ I, ∀ x,
      x ∈ E ‘ s ↔ Admit s (E ↾ s) (P (E ↾ s) s) (E ‘ s) x :=
  ⟨_,widths_on P dP I ord⟩

/-- For intervals with a nonzero lower endpoint, the available history
at s is the graph only on the intersection of the interval with s. -/
theorem history_interchange (F : V → V) (dF : ℒₛₑₜ-function₁ F) (I s : V) :
    (history F dF I) ↾ s = (history F dF s) ↾ I := by
  have aux (A B p : V) (h : p ∈ (history F dF A) ↾ B) :
      p ∈ (history F dF B) ↾ A := by
    obtain ⟨hp,_,hb,_,eq⟩ := mem_restrict_iff.mp h
    obtain ⟨i,hi,rfl⟩ := (mem_history _ _).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_iff.mp eq
    exact kpair_mem_restrict_iff.mpr ⟨(pair_history _ _).mpr ⟨hb,rfl⟩,hi⟩
  exact mem_ext_iff.mpr fun p => ⟨aux I s p,aux s I p⟩

include dP in
/-- The same set recursion on any set of ordinals. The recursion uses
the full history to recover the current width and passes only the requested
indices to the constructor. -/
theorem width_interval (I : V) (ord : ∀ s ∈ I, IsOrdinal s) :
    ∃ E : V, WidthsOn P I E := by
  let step (R : V) := Classical.choose! (stage_unique P dP (R ↾ I) (domain R))
  have ds := stage_def P dP
  have relation : ℒₛₑₜ-relation (fun L R => Stage P (R ↾ I) (domain R) L) := by
    definability
  have d : ℒₛₑₜ-function₁ step := Language.Definable.of_iff relation
    (fun v => Classical.choose!_eq_iff_right (stage_unique P dP ((v 1) ↾ I) (domain (v 1))))
  let F := transfiniteRec step d
  have dF : ℒₛₑₜ-function₁ F := transfiniteRec_definable d
  refine ⟨history F dF I,history_function _ _ _,history_domain _ _ _,?_⟩
  intro s hs
  let R := history F dF s
  have eq : F s = step R := transfiniteRec_spec step d ⟨s,ord s hs⟩
  have spec : Stage P (R ↾ I) (domain R) (F s) :=
    (Classical.choose!_eq_iff_right (stage_unique P dP (R ↾ I) (domain R))).mp eq
  have dom : domain R = s := history_domain _ _ _
  rw [history_interchange,history_value _ _ hs]
  rwa [dom] at spec

end Cardinals.Triples.Trees
end
