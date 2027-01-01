module

public import Cardinals.Triples.TreeInitial
public import Cardinals.Triples.TreeAction

/-!
# Comparing constructions in a common model

Any two forest graphs agree at every shared width. An existential formula
can therefore select a label without naming a particular construction.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {E D I J s t x i j k l : V} {A : V → V → Prop}

-- Keep the definability rules without unfolding set constructors during search.
local macro "tree_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

theorem Forest.agree (a : Forest I E A) (b : Forest J D A)
    (dA : ℒₛₑₜ-relation A) (hi : s ∈ I) (hj : s ∈ J) : E ‘ s = D ‘ s := by
  refine Huge.set_induction (fun u => u ∈ I → u ∈ J → E ‘ u = D ‘ u)
    (by tree_def) ?_ s hi hj
  intro u ih ui uj
  have ou := a.ord_at ui
  have eq : ∀ r ∈ u, E ‘ r = D ‘ r := fun r hr =>
    ih r hr (a.earlier ui hr) (b.earlier uj hr)
  apply (stage_unique (Law A) (law_def dA) D u).unique _ (b.stage u uj)
  intro y
  rw [a.stage _ ui]
  exact ⟨admit_change eq,admit_change (fun r hr => (eq _ hr).symm)⟩

theorem concrete_forest (o : IsOrdinal I) : ∃ E, Forest I E (Interaction (V := V)) :=
  forest_exists o interaction_def

/-- Four ordinary points in the action of a single label. -/
def Runs (s x i j k l : V) : Prop :=
  firstMove s x = i ∧ act s x i = j ∧ act s x j = k ∧ act s x k = l ∧
    i ∈ s ∧ j ∈ s ∧ k ∈ s ∧ l ∈ s

def Realized (s x i j k l : V) : Prop :=
  (∃ E, Forest (succ s) E Interaction ∧ x ∈ E ‘ s) ∧ Runs s x i j k l

theorem Forest.realized_iff (a : Forest I E Interaction) (hs : s ∈ I) :
    Realized s x i j k l ↔ x ∈ E ‘ s ∧ Runs s x i j k l := by
  have os := a.ord_at hs
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨D,b,h⟩
    rwa [a.agree b interaction_def hs (mem_succ_self _)]
  intro hx
  obtain ⟨D,b⟩ := concrete_forest (I := succ s) IsOrdinal.succ
  exact ⟨D,b,by rwa [← a.agree b interaction_def hs (mem_succ_self _)]⟩

theorem Runs.pad [IsOrdinal s] [IsOrdinal t] (h : Runs s x i j k l)
    (m : Shape s x) (st : s ⊆ t) : Runs t x i j k l := by
  obtain ⟨e,u,v,w,hi,hj,hk,hl⟩ := h
  refine ⟨?_,?_,?_,?_,st _ hi,st _ hj,st _ hk,st _ hl⟩
  · rw [m.first_pad st,e,shiftMarker_mem hi]
  · simpa only [shiftMarker_mem hi,u,shiftMarker_mem hj] using m.act_pad st i
  · simpa only [shiftMarker_mem hj,v,shiftMarker_mem hk] using m.act_pad st j
  · simpa only [shiftMarker_mem hk,w,shiftMarker_mem hl] using m.act_pad st k

/-- Padding of the exact trajectory within one membership structure. -/
theorem Realized.pad [IsOrdinal s] [IsOrdinal t] (h : Realized s x i j k l)
    (st : s ⊆ t) : Realized t x i j k l := by
  obtain ⟨E,a⟩ := concrete_forest (I := succ t) IsOrdinal.succ
  have ht := mem_succ_self t
  have hs := a.within ht st
  obtain ⟨hx,r⟩ := (a.realized_iff hs).mp h
  exact (a.realized_iff ht).mpr ⟨a.pad_le interaction_stable ht st _ hx,r.pad (a.shape hs hx) st⟩

end Cardinals.Triples.Trees
end

