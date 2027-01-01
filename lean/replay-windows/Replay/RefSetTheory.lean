module
public import Replay.RefSchemeCode
public import Replay.RefZermelo
public import Replay.RefSeparation

@[expose] public section

/-! The nonlogical part of set theory, with separation and collection
at every formula and with arbitrary parameters. An additional finite
axiom list can carry a large-cardinal assertion. The separate parameter
for the remaining logical axioms must be supplied explicitly. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert
open Product.Family Logic Host

variable {ax bx : ArForm} {A B : Form → Prop}

theorem Adequate.union (ha : Adequate ax A) (hb : Adequate bx B) :
    Adequate (disj ax bx) (fun f => A f ∨ B f) :=
  ⟨fun f h => (disj_sat _ _ _ _).mpr (h.imp (ha.1 f) (hb.1 f)),
    fun x h => ((disj_sat _ _ _ _).mp h).imp (ha.2 x) (hb.2 x)⟩

namespace Sets
open Schemas

def nonlogical (extra : List Form) (f : Form) : Prop :=
  (separation.Instance f ∨ collection.Instance f) ∨ f ∈ fixed ++ extra

def axioms (extra : List Form) : ArForm :=
  disj (disj separation.test collection.test) (catalog (fixed ++ extra))

theorem adequate (extra : List Form) : Adequate (axioms extra) (nonlogical extra) :=
  (separation.adequate.union collection.adequate).add _

def base (logic : ArForm) (extra : List Form) : ArForm :=
  disj logic (axioms extra)

def system (L : Form → Prop) (extra : List Form) : Form → Prop :=
  Extend (fun f => L f ∨ nonlogical extra f)

theorem system_adequate (h : Adequate ax A) (extra : List Form) :
    Adequate (extend (base ax extra)) (system A extra) :=
  (h.union (adequate extra)).extend_iff

def consistency (logic : ArForm) (extra : List Form) : Arith.Fm Empty :=
  Con (extend (base logic extra))

theorem standard_consistency (h : Adequate ax A) (extra : List Form) (ρ : ℕ → ℕ) :
    Arith.Fm.raw standard standardBinary.key ρ (consistency ax extra) ↔
      ¬ Proof (system A extra) Infer .bot :=
  (consistency_standard _ ρ).trans (not_congr (adequate_iff (system_adequate h extra)))

theorem checked_iff (h : Adequate ax A) (extra : List Form) :
    (∃ s m n, checkTape (localRule (extend (base ax extra))) s m n = true) ↔
      Proof (system A extra) Infer .bot :=
  (checkTape_exists _).trans (adequate_iff (system_adequate h extra))

theorem conditional_lower (h : Adequate ax A) (extra : List Form)
    (hp : Two.Provable Theory (compositional (base ax extra))) :
    (∀ ρ, Arith.Fm.raw standard standardBinary.key ρ (consistency ax extra) ↔
      ¬ Proof (system A extra) Infer .bot) ∧
    PA.Derivable (.imp PA.feedback (consistency ax extra)) ∧
    PA.Derivable (.imp PA.feedbackOften (consistency ax extra)) :=
  extend_transfer (h.union (adequate extra)) hp

theorem conditional_fixed {d : ℕ} (extra : List Form)
    (hp : Two.Provable (TheoryAt d) (compositional (base ax extra))) (fixedDepth : Bool) :
    PA.Derivable (.imp (PA.feedbackAt fixedDepth (max d 50)) (consistency ax extra)) :=
  fixed_lower hp fixedDepth


variable {D : Type} (R : D → D → Prop)

/-- The structure quantifies over its own elements. The schemes range
over all standard formulas with arbitrary parameters in that structure. -/
structure Axioms : Prop extends Fixed R where
  separate : ∀ f : Form, ∀ s a, ∃ b, ∀ x, R x b ↔ R x a ∧ f.eval R (assign s 0 x)
  collect : ∀ f : Form, ∀ s a, (∀ x, R x a → ∃ y, f.eval R (assign (assign s 0 x) 1 y)) →
    ∃ b, ∀ x, R x a → ∃ y, R y b ∧ f.eval R (assign (assign s 0 x) 1 y)

theorem models_nonlogical [Nonempty D] (extra : List Form) :
    Models R (nonlogical extra) ↔ Axioms R ∧ (∀ f ∈ extra, ∀ s, f.eval R s) := by
  constructor
  · intro h
    have base : Fixed R := (models_fixed R).mp
      fun f hf => h f (.inr (List.mem_append.mpr (.inl hf)))
    have sep := (separation_schema R).mp (fun f => h _ (.inl (.inl ⟨f,rfl⟩)))
    have coll := (collection_schema R).mp (fun f => h _ (.inl (.inr ⟨f,rfl⟩)))
    exact ⟨⟨base,sep,coll⟩,fun f hf => h f (.inr (List.mem_append.mpr (.inr hf)))⟩
  rintro ⟨base,h⟩ f ((⟨p,rfl⟩|⟨p,rfl⟩)|hf)
  · exact (separation_schema R).mpr base.separate p
  · exact (collection_schema R).mpr base.collect p
  rcases List.mem_append.mp hf with hf|hf
  · exact (models_fixed R).mpr base.toFixed _ hf
  exact h f hf

/-- A standard-model check on the premise. This theorem does not
produce the two-sorted derivation required by conditional_lower. -/
theorem standard_truth [Countable D] [Nonempty D] (ha : Adequate ax A)
    (hl : Models R A) (hz : Axioms R) (extra : List Form)
    (he : ∀ f ∈ extra, ∀ s, f.eval R s) (ns : List ℕ) (ss : List (ℕ → Bool)) :
    standard.ambient.eval (compositional (base ax extra)) ns ss := by
  apply compositional_of_model (R := R) (ha.union (adequate extra)) _ ns ss
  intro f hf
  exact hf.elim (hl _) ((models_nonlogical R extra).mpr ⟨hz,he⟩ _)

end Sets
end Replay.Refutation.Hilbert
