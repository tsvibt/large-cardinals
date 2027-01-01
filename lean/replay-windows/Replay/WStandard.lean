module
public import Replay.WRead

@[expose] public section

/-! An exact check on the meaning of the coded-model sentence in
standard second-order arithmetic, with no assumption of well-foundedness. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Coded
open Host Product.Family

private theorem binaryTable (P : ℕ → ℕ → Prop) :
    ∃ r : ℕ → Bool, ∀ i j, r (pack natOps i j) = true ↔ P i j := by
  classical
  refine ⟨fun x => decide (∃ i j, pack natOps i j = x ∧ P i j),?_⟩
  intro i j
  simp [Form.pack_eq]

private theorem ternaryTable (P : ℕ → ℕ → ℕ → Prop) :
    ∃ g : ℕ → Bool, ∀ i j k, g (pack natOps (pack natOps i j) k) = true ↔ P i j k := by
  obtain ⟨g,h⟩ := binaryTable (fun t k => ∃ i j, pack natOps i j = t ∧ P i j k)
  exact ⟨g,fun i j k => by simp [h,Form.pack_eq]⟩

variable {ax : ArForm} {A : Form → Prop} (ha : Adequate ax A)
include ha

/-- A countably infinite structure can be presented on ℕ. Finite
updates of a single assignment suffice even for infinitely many axioms. -/
theorem write_model {R : ℕ → ℕ → Prop} (h : Models R A) (ns : List ℕ) (ss : List (ℕ → Bool)) :
    standard.ambient.eval (model ax) ns ss := by
  obtain ⟨σ,hu⟩ := assignments (D := ℕ)
  obtain ⟨r,hr⟩ := binaryTable R
  obtain ⟨g,hg⟩ := ternaryTable (fun w i x => σ w i = x)
  obtain ⟨e,he⟩ := ternaryTable (fun w i u => ∀ j, j ≠ i → σ u j = σ w j)
  obtain ⟨v,hv⟩ := binaryTable (fun a w => (decode a).eval R (σ w))
  have ev (a w) : truth standard.ambient v a w ↔ (decode a).eval R (σ w) := hv _ _
  have ed (w i u) : edge standard.ambient e w i u ↔ ∀ j, j ≠ i → σ u j = σ w j := he _ _ _
  have onto (w i x) : ∃ u, edge standard.ambient e w i u ∧ σ u i = x := by
    obtain ⟨u,hu⟩ := hu w i x
    exact ⟨u,(ed _ _ _).mpr (by intro j hj; simp [hu,assign,hj]),by simp [hu,assign]⟩
  apply (model_eval _ _ _ _).mpr
  refine ⟨r,g,e,v,σ,⟨hg,ed,onto,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro i j w
    change truth standard.ambient v (pack natOps (pack natOps i j) 1) w ↔ _
    rw [ev,decode_eq,Form.eval]
  · intro i j w
    change truth standard.ambient v (pack natOps (pack natOps i j) 2) w ↔ _
    rw [ev,decode_mem,Form.eval]
    exact (hr _ _).symm
  · exact fun w => (ev 0 w).mpr (by rw [decode_zero]; exact id)
  · exact fun w ht => by simpa [decode_one,Form.eval] using (ev 1 w).mp ht
  · exact fun a ha' w => (ev a w).mpr (h _ (ha.2 _ ha') _)
  · intro a c w
    change truth standard.ambient v (impCode natOps a c) w ↔ _
    rw [ev,decode_imp,Form.eval,ev,ev]
  · intro a i w
    change truth standard.ambient v (genCode natOps i a) w ↔ _
    rw [ev,decode_gen,Form.eval]
    constructor
    · intro all u ue
      have eq : σ u = assign (σ w) i (σ u i) := by
        funext j
        by_cases hj : j = i
        · simp [assign,hj]
        simp [assign,hj,(ed _ _ _).mp ue j hj]
      exact (ev _ _).mpr (eq.symm ▸ all _)
    intro all x
    obtain ⟨u,eq⟩ := hu w i x
    rw [← eq]
    exact (ev _ _).mp (all u ((ed _ _ _).mpr (by intro j hj; simp [eq,assign,hj])))
  exact fun w i => (ed _ _ _).mpr fun _ _ => rfl

theorem standard_iff (ns : List ℕ) (ss : List (ℕ → Bool)) :
    standard.ambient.eval (model ax) ns ss ↔ ∃ R : ℕ → ℕ → Prop, Models R A := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := read_model ha standardLaws.basic ns ss h
    exact ⟨_,hr⟩
  rintro ⟨R,h⟩
  exact write_model ha h ns ss

end Replay.Refutation.Hilbert.Coded
