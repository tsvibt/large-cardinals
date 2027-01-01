module

public import Cardinals.Triples.UltraSeed

/-! The closure calculation for the seed. The families being assembled are
coded in the source model. For nonstandard models this distinction matters.
There is no assumption of closure under arbitrary external sequences. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I U k l n : V}

namespace Ultra
variable (h : Ultra I U)
include h

theorem j_eval (f a : V) : (h.j f) ‘ (h.j a) = h.j (f ‘ a) := by
  have p := h.elementary value.dfn ![f ‘ a,f,a]
  simpa [Function.comp_def,eq_comm] using p

/-- Every ultrapower element is a value of an image function at the seed. -/
theorem seed_eval (f : Graph I) : (h.j f.code) ‘ h.seed = h.mk f := by
  let idG := Graph.ofDef I (fun i => i) (by definability)
  have l := h.los value.dfn ![f,Graph.const I f.code,idG]
  have p : Large U (fun i =>
      V ⊧/(fun j => (![f,Graph.const I f.code,idG] j).read i) value.dfn) := by
    apply h.all_large
    intro i hi
    simp [idG,Graph.read_const _ _ hi,Graph.read_ofDef _ _ _ hi]
    rfl
  symm
  simpa [Function.comp_def,j,seed,idG] using ((l.mpr p) : _)

/-- Set-likeness before collapse. All predecessors of g have representatives
in a single set of the source. -/
theorem predecessors (g : Graph I) :
    ∃ Y : V, ∀ x ∈ h.mk g, ∃ f : Graph I, f.code ∈ Y ^ I ∧ h.mk f = x := by
  let Y := (⋃ˢ range g.code) ∪ ({∅} : V)
  refine ⟨Y,?_⟩
  intro x hx
  obtain ⟨f,rfl⟩ := h.surj x
  obtain ⟨D,hD,p⟩ := (h.mk_mem f g).mp hx
  let R (i z : V) := f.read i ∈ Y → z = f.read i
  have total (i : V) (_ : i ∈ I) : ∃ z ∈ Y, R i z := by
    by_cases a : f.read i ∈ Y
    · exact ⟨_,a,fun _ => rfl⟩
    · exact ⟨∅,by simp [Y],fun b => (a b).elim⟩
  obtain ⟨r,hr,eq⟩ := bounded_choice I Y R (by unfold R; definability) total
  refine ⟨⟨r,Y,hr⟩,hr,(h.mk_eq _ _).mpr ⟨D,hD,?_⟩⟩
  intro i hi
  have hI := (h.2.1 D hD).1 i hi
  obtain ⟨_,hg⟩ := g.total
  exact eq i hI (mem_union_iff.mpr (.inl (mem_sUnion_iff.mpr
    ⟨_,value_mem_range hg hI,p i hi⟩)))

/-- Countable completeness rules out descending chains coded by a source
set. External chains in externally ill-founded models are not excluded. -/
theorem no_descent (comp : CompleteAt I U k) (hw : ω ∈ k) (F : V) :
    ¬ ∀ a ∈ (ω : V), Large U (fun i => (F ‘ (succ a)) ‘ i ∈ (F ‘ a) ‘ i) := by
  intro chain
  let R (a D : V) := ∀ i ∈ D, (F ‘ (succ a)) ‘ i ∈ ((F ‘ a) ‘ i)
  obtain ⟨f,hf,chosen⟩ := bounded_choice ω U R (by unfold R; definability) chain
  obtain ⟨D,hD,meet⟩ := comp ω hw f hf
  obtain ⟨i,hi⟩ := h.pick hD
  obtain ⟨S,hS⟩ := replacement_exists ω (fun a => (F ‘ a) ‘ i) (by definability)
  have : IsNonempty S := ⟨_,(hS _).mpr ⟨_,zero_mem_ω,rfl⟩⟩
  obtain ⟨x,hx,minimal⟩ := foundation S
  obtain ⟨a,ha,rfl⟩ := (hS x).mp hx
  exact minimal _ ((hS _).mpr ⟨_,ω_succ_closed ha,rfl⟩)
    (chosen a ha i (((meet i).mp hi).2 a ha))

end Ultra

namespace Witness
variable (W : Witness k l n U)
include W

/-- Given a source graph F containing the representative codes, the target
has an internal graph on the seed taking the requested values. -/
theorem assemble (F : V) :
    ∃ g : Graph W.ultra.seed, ∀ a ∈ n, ∀ f : Graph (℘ n), F ‘ a = f.code →
      g.read (W.ultra.j a) = W.ultra.mk f := by
  let h := W.ultra
  obtain ⟨g,hg⟩ := Graph.exists_of_def h.seed
    (fun i => ((h.j F) ‘ i) ‘ h.seed) (by definability)
  refine ⟨g,?_⟩
  intro a ha f eq
  rw [hg _ ((W.seed_iff _).mpr ⟨a,ha,rfl⟩),h.j_eval,eq,h.seed_eval]

/-- Length-n closure. The increasing enumeration e of the seed has
domain j(l), the target copy of n. A single e works for all families F. -/
theorem closure :
    ∃ e, Bij e (W.ultra.j l) W.ultra.seed ∧
    (∀ x ∈ W.ultra.j l, ∀ y ∈ W.ultra.j l, (x ∈ y ↔ e ‘ x ∈ e ‘ y)) ∧
    ∀ F : V, ∃ g : Graph (W.ultra.j l), ∀ x ∈ W.ultra.j l, ∀ a ∈ n,
      e ‘ x = W.ultra.j a → ∀ f : Graph (℘ n), F ‘ a = f.code →
        g.read x = W.ultra.mk f := by
  obtain ⟨e,bij,inc⟩ := W.seed_types.2
  refine ⟨e,bij,inc,?_⟩
  intro F
  obtain ⟨s,hs⟩ := W.assemble F
  obtain ⟨g,hg⟩ := Graph.exists_of_def (W.ultra.j l)
    (fun i => s.read (e ‘ i)) (by definability)
  refine ⟨g,?_⟩
  intro x hx a ha ex f eq
  rw [hg x hx,ex,hs a ha f eq]

/-- Every subset of a small ordinal is fixed in the same sense as the
ordinal itself. -/
theorem small_subset (b : V) (hb : b ∈ k) (A : V) (sub : A ⊆ b) (x : W.ultra.Model) :
    x ∈ W.ultra.j A ↔ ∃ a ∈ A, W.ultra.j a = x := by
  constructor
  · intro hx
    obtain ⟨a,_,rfl⟩ := (W.critical.1 b hb x).mp
      (((W.ultra.elementary.subset_iff _ _).mp sub) _ hx)
    exact ⟨_,(W.ultra.elementary.mem_iff _ _).mpr hx,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact (W.ultra.elementary.mem_iff _ _).mp ha

end Witness
end Cardinals.Triples.Huge
end
