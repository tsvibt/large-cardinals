module

public import Cardinals.GreedyWords.Caps
public import Cardinals.GreedyWords.RankAction
public import Mathlib.ModelTheory.Encoding

/-! Set-sized Vopěnka for arbitrary families in countable languages.
Use a countable expansion of rank levels. Truth at smaller levels is
included as ordinary external relations, one for each finite formula. -/

@[expose] public section
namespace Cardinals.GreedyWords
noncomputable section
open FirstOrder FirstOrder.Language ZFSet Ordinal Set
universe u

/-- Distinct structures, without any definability or uniformity requirement.
The carriers are sets in V_κ. A countable signature and finite arities
keep the interpretations there as well at an inaccessible κ. -/
structure Vopenka (κ : Cardinal.{u}) : Prop where
  inaccessible : κ.IsInaccessible
  families : ∀ (L : Language.{0,0}), Countable L.Symbols →
    ∀ F : Index κ → Σ X : ZFSet.{u}, L.Structure X, Function.Injective F →
      (∀ i, (F i).1 ∈ V_ κ.ord) →
      ∃ i j, i ≠ j ∧ Nonempty
        (@ElementaryEmbedding L (F i).1 (F j).1 (F i).2 (F j).2)

namespace Family
open Rank

inductive Rel : ℕ → Type
  | label : Rel 1
  | ordinal : Rel 1
  | lower : Rel 2
  | inside : Rel 2
  | graph (k : ℕ) : Rel 3
  | truth {n : ℕ} (φ : lang.Formula (Fin n)) : Rel (n+1)

def vocabulary : Language := ⟨fun _ => Empty, Rel⟩

theorem countable : Countable vocabulary.Symbols := by
  have : Countable (Σ n, Symbol n) := by
    apply Function.Surjective.countable (f := fun b : Bool =>
      if b then (⟨2,Symbol.mem⟩ : Σ n, Symbol n) else ⟨1,Symbol.mark⟩)
    rintro ⟨_,r⟩
    cases r
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  have : Countable lang.Symbols := by unfold Language.Symbols lang; infer_instance
  let list : (Bool ⊕ Bool) ⊕ ℕ ⊕ (Σ n, lang.Formula (Fin n)) → Σ n, Rel n
    | .inl (.inl false) => ⟨_,.label⟩
    | .inl (.inl true) => ⟨_,.ordinal⟩
    | .inl (.inr false) => ⟨_,.lower⟩
    | .inl (.inr true) => ⟨_,.inside⟩
    | .inr (.inl k) => ⟨_,.graph k⟩
    | .inr (.inr ⟨_,φ⟩) => ⟨_,.truth φ⟩
  have : Countable (Σ n, Rel n) := by
    apply Function.Surjective.countable (f := list)
    rintro ⟨_,r⟩
    cases r with
    | label => exact ⟨.inl (.inl false),rfl⟩
    | ordinal => exact ⟨.inl (.inl true),rfl⟩
    | lower => exact ⟨.inl (.inr false),rfl⟩
    | inside => exact ⟨.inl (.inr true),rfl⟩
    | graph k => exact ⟨.inr (.inl k),rfl⟩
    | truth φ => exact ⟨.inr (.inr ⟨_,φ⟩),rfl⟩
  unfold Language.Symbols vocabulary
  infer_instance

variable {κ : Cardinal.{u}} {q : Index κ → Index κ} (D : Caps q) (A : Set ZFSet.{u})

def inCap (p x : Ordinal.{u}) : Prop :=
  ∃ a : Index κ, p = a.val ∧ x < D.cap a

def graph (k : ℕ) (p x y : Ordinal.{u}) : Prop :=
  ∃ a : Index κ, p = a.val ∧ ∃ h : x < D.cap a, (D.ops (D.cap a) k ⟨x,h⟩).val = y

def sat {n : ℕ} (φ : lang.Formula (Fin n)) (t : Ordinal.{u}) (v : Fin n → ZFSet.{u}) : Prop :=
  ∃ w : Fin n → Point A t, (∀ k, (w k).val = v k) ∧ φ.Realize w

/-- In the last clause the zeroth coordinate names the smaller height.
The other coordinates are one assignment at that height. -/
def holds (i : Index κ) : ∀ {n}, Rel n → (Fin n → ZFSet.{u}) → Prop
  | _, .label, v => (v 0).rank = i.val
  | _, .ordinal, v => (v 0).rank.toZFSet = v 0
  | _, .lower, v => (v 0).rank < (v 1).rank
  | _, .inside, v => inCap D (v 0).rank (v 1).rank
  | _, .graph k, v => graph D k (v 0).rank (v 1).rank (v 2).rank
  | _, .truth φ, v => sat A φ (v 0).rank (fun k => v k.succ)

@[instance_reducible]
def model (i : Index κ) : vocabulary.Structure (↥(V_ (D.height i))) where
  funMap := fun {_} f => nomatch f
  RelMap := fun {_} r v => holds D A i r (fun k => (v k).val)

/-- Only the relational part of the elementary embedding is needed. -/
structure Action (i j : Index κ) where
  J : ZFSet.{u} → ZFSet.{u}
  maps : ∀ x, x.rank < D.height i → (J x).rank < D.height j
  preserves : ∀ {n} (r : Rel n) (v : Fin n → ZFSet.{u}), (∀ k, (v k).rank < D.height i) →
    (holds D A i r v ↔ holds D A j r (J ∘ v))

theorem get (h : Vopenka κ) : ∃ i j, i ≠ j ∧ Nonempty (Action D A i j) := by
  classical
  let F : Index κ → Σ X : ZFSet.{u}, vocabulary.Structure X :=
    fun i => ⟨V_ (D.height i),model D A i⟩
  have inj : Function.Injective F := by
    intro i j eq
    apply D.strict.injective
    have e : V_ (D.height i) = V_ (D.height j) := congrArg Sigma.fst eq
    simpa only [rank_vonNeumann] using congrArg ZFSet.rank e
  obtain ⟨i,j,ne,⟨f⟩⟩ := h.families vocabulary countable F inj (fun i =>
    mem_vonNeumann.mpr (by rw [show (F i).1 = V_ (D.height i) from rfl,rank_vonNeumann]
                           exact D.height_lt h.inaccessible i))
  let J (x : ZFSet.{u}) := if hx : x ∈ V_ (D.height i) then (f ⟨x,hx⟩).val else x
  refine ⟨i,j,ne,⟨⟨J,?_,?_⟩⟩⟩
  · intro x hx
    unfold J
    rw [dite_eq_left (mem_vonNeumann.mpr hx)]
    exact mem_vonNeumann.mp (f _).property
  · intro n r v hv
    let w : Fin n → (F i).1 := fun k => ⟨v k,mem_vonNeumann.mpr (hv k)⟩
    have eq : J ∘ v = fun k => (f (w k)).val := by
      funext k
      exact dite_eq_left (mem_vonNeumann.mpr (hv k))
    rw [eq]
    exact (@ElementaryEmbedding.map_rel vocabulary (F i).1 (F j).1 (F i).2 (F j).2 f n r w).symm

end Family
end
end Cardinals.GreedyWords
