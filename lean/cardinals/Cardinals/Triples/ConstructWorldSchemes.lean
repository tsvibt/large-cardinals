module

public import Cardinals.Triples.ConstructGraph
public import Cardinals.Triples.ConstructSemantics

/-! Separation and Replacement from selection on the listed sets. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 3000000

variable {V : Type} [SetStructure V]

theorem eval_one_sat {C : V → Prop} (φ : SetTheorySemiproposition 1)
    (x : World C) (ε : ℕ → World C) :
    Semiformula.Eval ![x] ε φ ↔ Sat C φ ![x.val] (fun j => (ε j).val) := by
  rw [eval_iff_sat]
  have eq : (fun i => (![x] i).val) = ![x.val] := by funext i; rw [Subsingleton.elim i 0]; rfl
  rw [eq]

theorem eval_two_sat {C : V → Prop} (φ : SetTheorySemiproposition 2)
    (x y : World C) (ε : ℕ → World C) :
    Semiformula.Eval ![x,y] ε φ ↔ Sat C φ ![x.val,y.val] (fun j => (ε j).val) := by
  rw [eval_iff_sat]
  have eq : (fun i => (![x,y] i).val) = ![x.val,y.val] := by
    funext i
    have hi : i = 0 ∨ i = 1 := by decide +revert
    rcases hi with rfl | rfl <;> rfl
  rw [eq]

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {ops : List Operation}

/-- A semantic selection rule for standard formulas with listed parameters
and assignments given by tracked definable functions. -/
def HasSelection (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (ops : List Operation) : Prop :=
  ∀ {n} (φ : SetTheorySemiproposition n) (ε : ℕ → V), (∀ j, Member ops (ε j)) →
    ∀ (X : V), Member ops X → ∀ (e : V → Fin n → V),
      (∀ i, Tracks ops X (fun u => e u i)) →
      (∀ i, ℒₛₑₜ-function₁ (fun u => e u i)) →
      Select ops X (fun u => Sat (Member ops) φ (e u) ε)

local notation "𝒲" => World (Member (V := V) ops)
variable (h : Adequate V ops) (sel : HasSelection V ops)
include h sel

theorem world_separation (φ : SetTheorySemiproposition 1) (ε : ℕ → 𝒲) (X : 𝒲) :
    ∃ Y : 𝒲, ∀ y : 𝒲, y ∈ Y ↔ y ∈ X ∧ Semiformula.Eval ![y] ε φ := by
  obtain ⟨Y,hY,spec⟩ := sel φ (fun j => (ε j).val) (fun j => (ε j).property)
    X.val X.property (fun u => ![u])
    (by intro i; rw [Subsingleton.elim i 0]; exact h.identity X.property)
    (by intro i; rw [Subsingleton.elim i 0]; exact Language.DefinableFunction.projection 0)
  refine ⟨⟨Y,hY⟩,fun y => ?_⟩
  rw [eval_one_sat]
  exact spec y.val

theorem world_sep [Nonempty 𝒲] : 𝒲↓[ℒₛₑₜ] ⊧* 𝗦𝗘𝗣 := by
  constructor
  intro φ ax
  cases ax with
  | separation ψ =>
    simpa [Axiom.separationSchema,Matrix.constant_eq_singleton] using
      world_separation h sel ψ

/-- Even a partial relation suffices. Bound its listed values in the ambient
model by Replacement, enlarge the bound to a listed set, then select the
exact graph on the resulting rectangle and project to the second factor. -/
theorem image_sat (φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hε : ∀ j, Member ops (ε j)) {X : V} (hX : Member ops X)
    (single : ∀ x ∈ X, ∀ y z, Member ops y → Member ops z →
      Sat (Member ops) φ ![x,y] ε → Sat (Member ops) φ ![x,z] ε → y = z) :
    ∃ Y : V, Member ops Y ∧ ∀ y, y ∈ Y ↔
      Member ops y ∧ ∃ x ∈ X, Sat (Member ops) φ ![x,y] ε := by
  have defC : ℒₛₑₜ-predicate[V] (Member ops) := Catalogue.listed_def _
  have d := sat_def defC φ (fun x y => ![x,y]) ε (by
    intro i
    have hi : i = 0 ∨ i = 1 := by decide +revert
    rcases hi with rfl | rfl
    · exact Language.DefinableFunction.projection 0
    exact Language.DefinableFunction.projection 1)
  let R (x y : V) := Member ops y ∧ Sat (Member ops) φ ![x,y] ε
  have dr : ℒₛₑₜ-relation R :=
    Language.Definable.and (Language.DefinablePred.comp (P := Member ops)
      (Language.DefinableFunction.projection 1)) d
  obtain ⟨A,spec⟩ := OrdinalRun.partial_range X R dr
    (fun x hx y z hy hz => single x hx y z hy.1 hz.1 hy.2 hz.2)
  obtain ⟨f,_,_,hb,cov⟩ := cover ops A
  have graph := sel φ ε hε (X ×ˢ range f) (h.prod hX hb)
    (fun u => ![kpair.π₁ u,kpair.π₂ u]) (by
      intro i
      have hi : i = 0 ∨ i = 1 := by decide +revert
      rcases hi with rfl | rfl
      · exact h.first hb hX
      exact h.second hb hX) (by
      intro i
      have hi : i = 0 ∨ i = 1 := by decide +revert
      rcases hi with rfl | rfl
      · change ℒₛₑₜ-function₁[V] kpair.π₁
        definability
      change ℒₛₑₜ-function₁[V] kpair.π₂
      definability)
  obtain ⟨Y,hY,im⟩ := h.project graph
  refine ⟨Y,hY,fun y => ?_⟩
  rw [im]
  simp only [kpair.π₁_kpair,kpair.π₂_kpair]
  constructor
  · exact fun t => ⟨down h.toClosedList hb t.1,t.2⟩
  rintro ⟨hy,x,hx,t⟩
  exact ⟨cov y ((spec y).mpr ⟨x,hx,hy,t⟩) hy,x,hx,t⟩

theorem world_partial_replacement (φ : SetTheorySemiproposition 2) (ε : ℕ → 𝒲) (X : 𝒲)
    (single : ∀ x ∈ X, ∀ y z : 𝒲,
      Semiformula.Eval ![x,y] ε φ → Semiformula.Eval ![x,z] ε φ → y = z) :
    ∃ Y : 𝒲, ∀ y : 𝒲, y ∈ Y ↔ ∃ x ∈ X, Semiformula.Eval ![x,y] ε φ := by
  obtain ⟨Y,hY,spec⟩ := image_sat h sel φ (fun j => (ε j).val)
    (fun j => (ε j).property) X.property (by
      intro x hx y z hy hz ty tz
      let a : 𝒲 := ⟨x,down h.toClosedList X.property hx⟩
      apply (world_eq (C := Member ops) ⟨y,hy⟩ ⟨z,hz⟩).mp
      exact single a hx _ _ ((eval_two_sat φ a _ ε).mpr ty) ((eval_two_sat φ a _ ε).mpr tz))
  refine ⟨⟨Y,hY⟩,fun y => (spec y.val).trans ?_⟩
  constructor
  · rintro ⟨_,x,hx,t⟩
    let a : 𝒲 := ⟨x,down h.toClosedList X.property hx⟩
    exact ⟨a,hx,(eval_two_sat φ a y ε).mpr t⟩
  rintro ⟨x,hx,t⟩
  exact ⟨y.property,x.val,hx,(eval_two_sat φ x y ε).mp t⟩

theorem world_replacement (φ : SetTheorySemiproposition 2) (ε : ℕ → 𝒲)
    (total : ∀ x : 𝒲, ∃! y : 𝒲, Semiformula.Eval ![x,y] ε φ) (X : 𝒲) :
    ∃ Y : 𝒲, ∀ y : 𝒲, y ∈ Y ↔ ∃ x ∈ X, Semiformula.Eval ![x,y] ε φ :=
  world_partial_replacement h sel φ ε X (fun x _ _ _ => (total x).unique)

theorem world_repl [Nonempty 𝒲] : 𝒲↓[ℒₛₑₜ] ⊧* 𝗥𝗘𝗣𝗟 := by
  constructor
  intro φ ax
  cases ax with
  | replacement ψ =>
    simpa [Axiom.replacementSchema,Matrix.constant_eq_singleton,Matrix.comp_vecCons'] using
      world_replacement h sel ψ

end Cardinals.Triples.Construct
end
