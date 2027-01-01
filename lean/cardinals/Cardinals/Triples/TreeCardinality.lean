module

public import Cardinals.Triples.TreeCardCodes
public import Cardinals.Triples.TreeCardUnion
public import Cardinals.Triples.TreeLimit
public import Cardinals.Triples.TreeEnumeration

/-!
# The three cardinal estimates for the old forest

For an inaccessible μ, the levels at s < μ are short. The level at μ
is covered by those earlier levels. At μ+1 one stops at the unique
proper node of length μ. At a fixed bound on the remaining headers,
the whole slice is again short. The concrete forest therefore has an
internal enumeration by μ, including the full last child domain.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Trees
open Iteration
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {μ X Y Z D S I E T x y a b s : V}

local macro "card_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

namespace Forest
variable {A : V → V → Prop} (f : Forest I E A) (m : Inaccessible μ)
include f m

theorem short_levels (hi : μ ∈ I) :
    ∀ s ∈ μ, ∃ b ∈ μ, CardLE (E ‘ s) b :=
  fun _ hs => f.short_of_lt m (f.earlier hi hs) hs

theorem card_limit (hi : μ ∈ I) : CardLE (E ‘ μ) μ := by
  apply card_of_short_layers m (fun r x => x ∈ E ‘ r) (by card_def)
  · exact fun _ hx => f.occurs_earlier m hi (f.short_levels m hi) hx
  exact fun _ hr => ⟨_,f.short_levels m hi _ hr,fun _ _ h => h⟩

/-- Two possible terminal symbols suffice, even without assuming that
the exceptional label exists. -/
private theorem terminals (top : succ μ ∈ I) :
    ∃ T, Short μ T ∧ ∅ ∈ T ∧ ∀ z ∈ E ‘ (succ μ), len z = μ → z ∈ T := by
  have small := Short.singleton m (∅ : V)
  by_cases ex : ∃ x ∈ E ‘ (succ μ), x ≠ ∅ ∧ len x = μ
  · obtain ⟨x,hx,nx,lx⟩ := ex
    refine ⟨_,small.add_point m x,by simp,?_⟩
    intro z hz lz
    by_cases nz : z = ∅
    · simp [nz]
    exact mem_insert.mpr (.inl (f.exceptional_unique m top hz nz lz hx nx lx))
  refine ⟨_,small,by simp,fun z hz lz => mem_singleton_iff.mpr ?_⟩
  by_contra nz
  exact ex ⟨z,hz,nz,lz⟩

/-- Stopping does not identify two different trees. The full exceptional
label is a terminal value, and μ itself remains available in every mask. -/
theorem stopped_short (top : succ μ ∈ I) {d : V} (hd : d ∈ μ) :
    ∃ Y, Short μ Y ∧ ∀ x, x ∈ Y ↔ x ∈ E ‘ (succ μ) ∧ Stopped E μ d x := by
  have mi := f.earlier top (mem_succ_self _)
  obtain ⟨T,t,zT,stop⟩ := f.terminals m top
  obtain ⟨D,k,sub⟩ := short_alphabet (E := E) m hd
    (fun r hr => f.short_levels m mi r (m.1.transitive _ hd r hr))
  obtain ⟨Y,hY⟩ := separation_exists (E ‘ (succ μ)) (Stopped E μ d) (by card_def)
  have src {x : V} (hx : x ∈ Y) := ((hY x).mp hx).1
  have ne {x : V} (q : x ∉ T) : x ≠ ∅ := fun e => q (e.symm ▸ zT)
  have live {x : V} (hx : x ∈ Y) (q : x ∉ T) :
      len x ∈ d ∧ mask x ∩ μ ⊆ d ∧ ∀ i ∈ E ‘ (len x), Stopped E μ d (child x i) := by
    have p := (stopped_iff (src hx)).mp ((hY _).mp hx).2
    exact (p.resolve_left (ne q)).resolve_left (fun l => q (stop _ (src hx) l))
  have h : BoundedTrees E Y T (insert μ d) D := by
    have e := f.empty top
    refine ⟨(hY _).mpr ⟨e,(stopped_iff e).mpr (.inl rfl)⟩,zT,
      fun _ hx q => f.raw top (src hx) (ne q),?_,?_,?_⟩
    · intro x hx q
      refine ⟨?_,mem_insert.mpr (.inr (live hx q).1)⟩
      intro u hu
      rcases mem_succ_iff.mp ((f.law top (src hx) (ne q)).1.2.1 _ hu) with eq|lt
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert.mpr (.inr ((live hx q).2.1 _ (mem_inter_iff.mpr ⟨hu,lt⟩)))
    · exact fun _ hx q => sub _ (live hx q).1
    intro x hx q i hi
    exact (hY _).mpr ⟨f.child_mem top (src hx) (ne q) hi,(live hx q).2.2 i hi⟩
  exact ⟨Y,h.short m t ((Short.ordinal hd).add_point m μ) k,hY⟩

theorem card_succ (top : succ μ ∈ I) : CardLE (E ‘ (succ μ)) μ := by
  apply card_of_short_layers m (Stopped E μ) (by card_def)
  · exact fun _ hx => f.stopped_bound m top (f.short_levels m (f.earlier top (mem_succ_self _))) hx
  intro d hd
  obtain ⟨Y,h,hY⟩ := f.stopped_short m top hd
  exact ⟨Y,h,fun _ hx q => (hY _).mpr ⟨hx,q⟩⟩

omit f in
theorem enum_succ (a : Forest I E Interaction) (top : succ μ ∈ I) :
    ∃ e, Huge.Bij e μ (E ‘ (succ μ)) :=
  a.last_bij top (a.card_succ m top)

end Forest
end Cardinals.Triples.Trees
end
