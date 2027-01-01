module

public import Cardinals.Triples.UltraCones

/-! The transitive class collapse of the ultrapower. Both the target
predicate and the diagonal embedding are definable over the source model.
This construction uses internal well-foundedness, without assuming the
external membership relation of the model is well founded. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge
open Collapse

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I U k l n : V}

/-- A membership-preserving and reflecting equivalence is elementary
in the pure language. -/
theorem elementary_of_iso {A B : Type*} [SetStructure A] [SetStructure B]
    (e : A ≃ B) (mem : ∀ x y, x ∈ y ↔ e x ∈ e y) : Elementary e := by
  intro n φ v
  refine Tarski.Structure.ElementaryEquiv.eval_iff_of_equiv
    (b₁ := v) (b₂ := e ∘ v) (f₁ := Empty.elim) (f₂ := Empty.elim)
    e (by simp) (fun _ => rfl) ?_ ?_ φ
  · intro k r a b h
    cases r with
    | eq =>
      change a 0 = a 1 ↔ b 0 = b 1
      rw [← h,← h,e.injective.eq_iff]
    | mem =>
      change a 0 ∈ a 1 ↔ b 0 ∈ b 1
      rw [← h,← h]
      exact mem _ _
  · intro _ f
    cases f

namespace Ultra
variable (h : Ultra I U) (well : IsWellFoundedRel (fun _ => True) (Below U))

/-- The class of all collapsed values. -/
def target (_h : Ultra I U) (_well : IsWellFoundedRel (fun _ => True) (Below U)) :
    Set V := {y | ∃ f : V, Maps I U f y}

def collapse (a : h.Model) : V := (exists_maps well (Quotient.out a : Graph I)).choose

include h well

theorem collapse_maps (f : Graph I) : Maps I U f.code (h.collapse well (h.mk f)) := by
  let g : Graph I := Quotient.out (h.mk f)
  have eg : h.mk g = h.mk f := Quotient.out_eq _
  have q : Maps I U g.code (h.collapse well (h.mk f)) := (exists_maps well g).choose_spec
  obtain ⟨y,m⟩ := exists_maps well f
  exact (maps_eq h well q m).mpr ((h.mk_eq _ _).mp eg) ▸ m

theorem collapse_eq (x y : h.Model) : h.collapse well x = h.collapse well y ↔ x = y := by
  obtain ⟨f,rfl⟩ := h.surj x
  obtain ⟨g,rfl⟩ := h.surj y
  exact (maps_eq h well (h.collapse_maps well f) (h.collapse_maps well g)).trans
    (h.mk_eq f g).symm

theorem collapse_mem (x y : h.Model) : h.collapse well x ∈ h.collapse well y ↔ x ∈ y := by
  obtain ⟨f,rfl⟩ := h.surj x
  obtain ⟨g,rfl⟩ := h.surj y
  exact maps_mem h well (h.collapse_maps well f) (h.collapse_maps well g)

theorem collapse_onto (a : V) : a ∈ h.target well ↔ ∃ x, h.collapse well x = a := by
  constructor
  · rintro ⟨f,m⟩
    obtain ⟨T,_,hf,_⟩ := id m
    let g : Graph I := ⟨f,T,hf⟩
    exact ⟨h.mk g,(maps_eq h well (h.collapse_maps well g) m).mpr
      (h.all_large (fun _ _ => rfl))⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨f,rfl⟩ := h.surj x
    exact ⟨_,h.collapse_maps well f⟩

theorem transitive {a b : V} (ha : a ∈ h.target well) (hb : b ∈ a) :
    b ∈ h.target well := by
  obtain ⟨_,v⟩ := ha
  obtain ⟨_,m⟩ := maps_down well v hb
  exact ⟨_,m⟩

theorem collapse_down (a : h.Model) (b : V) :
    b ∈ h.collapse well a ↔ ∃ x ∈ a, h.collapse well x = b := by
  constructor
  · intro hb
    have ha := (h.collapse_onto well _).mpr ⟨a,rfl⟩
    obtain ⟨x,rfl⟩ := (h.collapse_onto well b).mp (h.transitive well ha hb)
    exact ⟨x,(h.collapse_mem well _ _).mp hb,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (h.collapse_mem well _ _).mpr hx

def iso : h.Model ≃ h.target well :=
  Equiv.ofBijective
    (fun x => ⟨h.collapse well x,(h.collapse_onto well _).mpr ⟨x,rfl⟩⟩)
    ⟨fun _ _ he => (h.collapse_eq well _ _).mp (congrArg Subtype.val he),
     fun a => by
       obtain ⟨x,hx⟩ := (h.collapse_onto well _).mp a.property
       exact ⟨x,Subtype.ext hx⟩⟩

theorem iso_elementary : Elementary (h.iso well) :=
  elementary_of_iso _ (fun x y => (h.collapse_mem well x y).symm)

/-- The collapsed diagonal embedding, as a map into the target class. -/
def embed : V → h.target well := h.iso well ∘ h.j

theorem embed_elementary : Elementary (h.embed well) :=
  (h.iso_elementary well).comp h.elementary

instance target_nonempty : Nonempty (h.target well) := ⟨h.embed well ∅⟩

instance target_zfc : (↥(h.target well))↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
  ⟨fun _ hσ => (h.embed_elementary well).equiv.models.mp (Theory.models V 𝗭𝗙𝗖 hσ)⟩

/-- The same map with the ambient universe as codomain, for replacement. -/
def image (a : V) : V := h.collapse well (h.j a)

theorem image_mem (x y : V) : h.image well x ∈ h.image well y ↔ x ∈ y :=
  (h.collapse_mem well _ _).trans (h.elementary.mem_iff _ _).symm

theorem image_iff (x y : V) :
    y = h.image well x ↔ ∃ f : V, Maps I U f y ∧ ∀ i ∈ I, f ‘ i = x := by
  constructor
  · rintro rfl
    exact ⟨_,h.collapse_maps well (Graph.const I x),Graph.read_const x⟩
  · rintro ⟨f,m,hf⟩
    refine (maps_eq h well m (h.collapse_maps well (Graph.const I x))).mpr ?_
    exact h.all_large (fun i hi => (hf i hi).trans (Graph.read_const x i hi).symm)

instance image_def : ℒₛₑₜ-function₁ h.image well := by
  have d : ℒₛₑₜ-relation (fun y x => ∃ f : V, Maps I U f y ∧ ∀ i ∈ I, f ‘ i = x) := by
    definability
  exact Language.Definable.of_iff d (fun v => h.image_iff well (v 1) (v 0))

instance target_def : ℒₛₑₜ-predicate (fun a => a ∈ h.target well) := by
  change ℒₛₑₜ-predicate (fun a => ∃ f : V, Maps I U f a)
  definability

theorem image_graph (A : V) :
    ∃ r : V, IsFunction r ∧ domain r = A ∧ ∀ x ∈ A, r ‘ x = h.image well x := by
  obtain ⟨g,e⟩ := Graph.exists_of_def A (h.image well) (h.image_def well)
  obtain ⟨_,hg⟩ := g.total
  exact ⟨g.code,IsFunction.of_mem hg,domain_eq_of_mem_function hg,e⟩

end Ultra
end Cardinals.Triples.Huge
end
