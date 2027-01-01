module

public import Cardinals.Triples.SepAxioms

/-!
# Standard atomic formulas on the quotient
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Profile.Matrix

variable {E : V → V → Prop} {S : V → V → V → Prop} {J : V}
open FFL.FirstOrder.SetTheory
/-- Representatives for an arbitrary set structure with the given
domain of names and the ambient atomic readings. -/
structure Presentation (E : V → V → Prop) (Dom : V → Prop) (α : Type*) [SetStructure α] where
  obj : ∀ x, Dom x → α
  onto : ∀ u, ∃ x, ∃ hx, obj x hx = u
  obj_eq : ∀ {x y} {hx : Dom x} {hy : Dom y}, obj x hx = obj y hy ↔ Related E x y
  obj_mem : ∀ {x y} {hx : Dom x} {hy : Dom y}, obj x hx ∈ obj y hy ↔ Member E x y

def ambient (W : Profile.World E) : Presentation E (Good E) W.Sets :=
  ⟨W.obj,W.onto,W.obj_eq,W.obj_mem⟩

variable {Dom : V → Prop} {α : Type*} [SetStructure α]
variable {W : Presentation E Dom α} {j : ℕ} {e : Fin j → α}

def NamesFor (W : Presentation E Dom α) (I : V) {j : ℕ} (e : Fin j → α) :=
  ∀ i : Fin j, ∃ h : Dom (zget I (i.val : V)), W.obj _ h = e i

theorem NamesFor.push (h : NamesFor W I e) (hx : Dom x) :
    NamesFor W (prepend x I) (W.obj x hx :> e) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.val_zero,Nat.cast_zero,hd_addr,Matrix.cons_val_zero] using
      (show ∃ h : Dom x, W.obj x h = W.obj x hx from ⟨hx,rfl⟩)
  | succ i =>
    simpa only [Fin.val_succ,Nat.cast_add,Nat.cast_one,tl_addr,Matrix.cons_val_succ] using h i

theorem NamesFor.term (h : NamesFor W I e) (t : ClosedSemiterm ℒₛₑₜ j) :
    ∃ a : Dom (addrVal j I ⌜t⌝), W.obj _ a = t.val e Empty.elim := by
  cases t with
  | bvar i => rw [Semiterm.empty_quote_bvar,addrVal,bound_position]; exact h i
  | fvar x => exact Empty.elim x
  | func r _ => exact Empty.elim r

def stdTag (r : (ℒₛₑₜ).Rel 2) : V := by
  cases r with
  | eq => exact ((0 : ℕ) : V)
  | mem => exact ((1 : ℕ) : V)

theorem NamesFor.atom (h : NamesFor W I e) (r : (ℒₛₑₜ).Rel 2) (v : Fin 2 → ClosedSemiterm ℒₛₑₜ j) :
    Interpreted E (stdTag r : V) (addrVal j I ⌜v 0⌝) (addrVal j I ⌜v 1⌝) ↔
      (α ⊧/e (FFL.FirstOrder.Semiformula.rel r v)) := by
  obtain ⟨hx,ex⟩ := h.term (v 0)
  obtain ⟨hy,ey⟩ := h.term (v 1)
  cases r with
  | eq =>
    change Interpreted E ((0 : ℕ) : V) _ _ ↔ (v 0).val e Empty.elim = (v 1).val e Empty.elim
    rw [← ex,← ey,W.obj_eq]
    simp [Interpreted]
  | mem =>
    change Interpreted E ((1 : ℕ) : V) _ _ ↔ (v 0).val e Empty.elim ∈ (v 1).val e Empty.elim
    rw [← ex,← ey,W.obj_mem]
    simp [Interpreted]

theorem NamesFor.positive (h : NamesFor W I e) (sat : Truth N E S Dom) (r : (ℒₛₑₜ).Rel 2)
    (v : Fin 2 → ClosedSemiterm ℒₛₑₜ j)
    (bd : (⌜FFL.FirstOrder.Semiformula.rel r v⌝ : V)+j ≤ N) :
    S ⌜FFL.FirstOrder.Semiformula.rel r v⌝ j I ↔
      (α ⊧/e (FFL.FirstOrder.Semiformula.rel r v)) := by
  have eq : (⌜FFL.FirstOrder.Semiformula.rel r v⌝ : V) =
      qqRel ((2 : ℕ) : V) (stdTag r) ?[⌜v 0⌝,⌜v 1⌝] := by cases r <;> rfl
  have hr : (ℒₛₑₜ).IsRel ((2 : ℕ) : V) (stdTag r) := by
    rw [Nat.cast_ofNat]
    cases r <;> apply binary_rel <;> simp [stdTag]
  have vec : IsSemitermVec ℒₛₑₜ ((2 : ℕ) : V) (j : V) ?[⌜v 0⌝,⌜v 1⌝] :=
    SemitermVec.isSemitermVec (fun i : Fin 2 => (⌜v i⌝ : Bootstrapping.Semiterm V ℒₛₑₜ j))
  rw [eq] at bd ⊢
  rw [sat.rel _ _ _ _ _ hr vec bd,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero]
  exact h.atom r v

theorem NamesFor.negative (h : NamesFor W I e) (sat : Truth N E S Dom) (r : (ℒₛₑₜ).Rel 2)
    (v : Fin 2 → ClosedSemiterm ℒₛₑₜ j)
    (bd : (⌜FFL.FirstOrder.Semiformula.nrel r v⌝ : V)+j ≤ N) :
    S ⌜FFL.FirstOrder.Semiformula.nrel r v⌝ j I ↔
      (α ⊧/e (FFL.FirstOrder.Semiformula.nrel r v)) := by
  have eq : (⌜FFL.FirstOrder.Semiformula.nrel r v⌝ : V) =
      qqNRel ((2 : ℕ) : V) (stdTag r) ?[⌜v 0⌝,⌜v 1⌝] := by cases r <;> rfl
  have hr : (ℒₛₑₜ).IsRel ((2 : ℕ) : V) (stdTag r) := by
    rw [Nat.cast_ofNat]
    cases r <;> apply binary_rel <;> simp [stdTag]
  have vec : IsSemitermVec ℒₛₑₜ ((2 : ℕ) : V) (j : V) ?[⌜v 0⌝,⌜v 1⌝] :=
    SemitermVec.isSemitermVec (fun i : Fin 2 => (⌜v i⌝ : Bootstrapping.Semiterm V ℒₛₑₜ j))
  rw [eq] at bd ⊢
  rw [sat.nrel _ _ _ _ _ hr vec bd,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero]
  exact not_congr (h.atom r v)

abbrev Rep (W : Profile.World E) (I : V) {j : ℕ} (e : Fin j → W.Sets) :=
  NamesFor (ambient W) I e

theorem Rep.push {W : Profile.World E} {e : Fin j → W.Sets} (h : Rep W I e) (hx : Good E x) :
    Rep W (prepend x I) (W.obj x hx :> e) := NamesFor.push h hx

end Profile.Matrix

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
