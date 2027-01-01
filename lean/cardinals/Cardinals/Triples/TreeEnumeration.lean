module

public import Cardinals.Triples.UltraNode
public import Cardinals.Triples.TreeInitial

/-!
# Exact enumerations from two internal injections

The graph constructor for the new row takes an enumeration by ν.
Use the injection by distinct initial masks to turn the upper size
estimate on the last level into that exact enumeration.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {X Y : V}

local macro "enum_def" : tactic =>
  `(tactic| aesop (config := { terminal := true, enableSimp := false })
    (rule_sets := [$(Lean.mkIdent `Definability):ident]))

/-- Schröder–Bernstein inside the membership model. The forward part S
is the least fixed point of T ↦ X ∖ g[Y ∖ f[T]], obtained by separation. -/
theorem bij_of_cardLE (a : CardLE X Y) (b : CardLE Y X) : ∃ e, Bij e X Y := by
  obtain ⟨f,hf,fi⟩ := a
  obtain ⟨g,hg,gi⟩ := b
  let P (T x : V) := ∀ y ∈ Y, g ‘ y = x → ∃ i ∈ T, f ‘ i = y
  have dp : ℒₛₑₜ-relation P := by unfold P; enum_def
  have mono {T R : V} (le : T ⊆ R) {x : V} (p : P T x) : P R x := by
    intro y hy eq
    obtain ⟨i,hi,rfl⟩ := p y hy eq
    exact ⟨i,le _ hi,rfl⟩
  let closed (T : V) := ∀ x ∈ X, P T x → x ∈ T
  have dc : ℒₛₑₜ-predicate closed := by unfold closed; enum_def
  obtain ⟨S,hs⟩ := separation_exists X (fun x => ∀ T ∈ ℘ X, closed T → x ∈ T) (by enum_def)
  have sx : S ⊆ X := fun _ h => ((hs _).mp h).1
  have least {T : V} (le : T ⊆ X) (c : closed T) : S ⊆ T :=
    fun _ h => ((hs _).mp h).2 T (mem_power_iff.mpr le) c
  have cs : closed S := by
    intro x hx p
    exact (hs _).mpr ⟨hx,fun T ht c => c x hx (mono (least (mem_power_iff.mp ht) c) p)⟩
  obtain ⟨D,hd⟩ := separation_exists X (P S) (by enum_def)
  have dx : D ⊆ X := fun _ h => ((hd _).mp h).1
  have ds : D ⊆ S := fun _ h => cs _ (dx _ h) ((hd _).mp h).2
  have sd := least dx (fun _ hx p => (hd _).mpr ⟨hx,mono ds p⟩)
  have eq (y : V) (hy : y ∈ Y) : g ‘ y ∈ S ↔ ∃ i ∈ S, f ‘ i = y := by
    constructor
    · intro h
      exact ((hd _).mp (sd _ h)).2 y hy rfl
    rintro ⟨i,hi,rfl⟩
    apply cs _ (Cardinals.Triples.Positive.at_argument hg hy).2
    exact fun _ m v => ⟨i,hi,(inj_eval hg gi m hy v).symm⟩
  let R (i y : V) := (i ∈ S ∧ f ‘ i = y) ∨ (i ∉ S ∧ g ‘ y = i)
  have tot (i : V) (hi : i ∈ X) : ∃ y ∈ Y, R i y := by
    by_cases m : i ∈ S
    · exact ⟨_,(Cardinals.Triples.Positive.at_argument hf hi).2,.inl ⟨m,rfl⟩⟩
    by_contra fail
    exact m (cs _ hi (fun y hy v => (fail ⟨y,hy,.inr ⟨m,v⟩⟩).elim))
  obtain ⟨e,he,h⟩ := bounded_choice X Y R (by unfold R; enum_def) tot
  have val {i y : V} (p : ⟨i,y⟩ₖ ∈ e) : R i y := by
    have w := h i (mem_of_mem_functions he p).1
    rwa [value_eq he p] at w
  refine ⟨e,he,?_,subset_antisymm (range_subset_of_mem_function he) ?_⟩
  · intro i j y u v
    have mi := mem_of_mem_functions he u
    have mj := mem_of_mem_functions he v
    rcases val u with ⟨si,iy⟩|⟨si,yi⟩ <;> rcases val v with ⟨sj,jy⟩|⟨sj,yj⟩
    · exact inj_eval hf fi mi.1 mj.1 (iy.trans jy.symm)
    · exact (sj (yj ▸ (eq y mi.2).mpr ⟨i,si,iy⟩)).elim
    · exact (si (yi ▸ (eq y mi.2).mpr ⟨j,sj,jy⟩)).elim
    exact yi.symm.trans yj
  intro y hy
  by_cases m : g ‘ y ∈ S
  · obtain ⟨i,hi,rfl⟩ := (eq y hy).mp m
    have w := ((h i (sx _ hi)).resolve_right (fun z => z.1 hi)).2
    rw [w]
    exact value_mem_range he (sx _ hi)
  have mem := (Cardinals.Triples.Positive.at_argument hg hy).2
  have w := ((h _ mem).resolve_left (fun z => m z.1)).2
  rw [← inj_eval hg gi (Cardinals.Triples.Positive.at_argument he mem).2 hy w]
  exact value_mem_range he mem

end Cardinals.Triples.Huge

namespace Cardinals.Triples.Trees.Forest
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I E n : V} (a : Forest I E Interaction)
include a

theorem initial_injection (top : succ n ∈ I) : CardLE n (E ‘ (succ n)) := by
  obtain ⟨f,hf,read⟩ := Huge.bounded_choice n (E ‘ (succ n)) (fun i x => x = initial E i)
    (by definability) (fun i hi => ⟨_,a.initial_mem top (mem_subset_refl _ _ hi),rfl⟩)
  refine ⟨_,hf,?_⟩
  intro i j x p q
  have e := (read i (mem_of_mem_functions hf p).1).symm.trans (Huge.value_eq hf p)
  have d := (read j (mem_of_mem_functions hf q).1).symm.trans (Huge.value_eq hf q)
  simpa only [initial_mask] using congrArg mask (e.trans d.symm)

theorem last_bij (top : succ n ∈ I) (size : CardLE (E ‘ (succ n)) n) :
    ∃ e, Huge.Bij e n (E ‘ (succ n)) :=
  Huge.bij_of_cardLE (a.initial_injection top) size

end Cardinals.Triples.Trees.Forest
end
