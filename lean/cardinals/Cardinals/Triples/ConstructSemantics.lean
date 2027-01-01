module

public import Cardinals.Triples.ConstructClass

/-! Relativized satisfaction of each standard first-order formula. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct

set_option maxHeartbeats 3000000

variable {V : Type} [SetStructure V] {C : V → Prop} {n m : ℕ}

/-- Relativize quantifiers of a standard formula to C. The assignment and
the parameters remain in the ambient model, even for values outside C. -/
def Sat (C : V → Prop) {n : ℕ} :
    SetTheorySemiproposition n → (Fin n → V) → (ℕ → V) → Prop
  | .verum, _, _ => True
  | .falsum, _, _ => False
  | .rel r t, e, ε => Tarski.Structure.rel (L := ℒₛₑₜ) r (fun i => (t i).val e ε)
  | .nrel r t, e, ε => ¬ Tarski.Structure.rel (L := ℒₛₑₜ) r (fun i => (t i).val e ε)
  | .and φ ψ, e, ε => Sat C φ e ε ∧ Sat C ψ e ε
  | .or φ ψ, e, ε => Sat C φ e ε ∨ Sat C ψ e ε
  | .all φ, e, ε => ∀ x, C x → Sat C φ (x :> e) ε
  | .exs φ, e, ε => ∃ x, C x ∧ Sat C φ (x :> e) ε

theorem world_val (t : SetTheorySemiterm ℕ n) (e : Fin n → World C) (ε : ℕ → World C) :
    (t.val e ε).val = t.val (fun i => (e i).val) (fun j => (ε j).val) := by
  cases t with
  | bvar | fvar => rfl
  | func f _ => exact Empty.elim f

omit [SetStructure V] in
theorem world_eq (x y : World C) : x = y ↔ x.val = y.val := Subtype.ext_iff

omit [SetStructure V] in
theorem world_cons (x : World C) (e : Fin n → World C) :
    (fun i => ((x :> e) i).val) = (x.val :> fun i => (e i).val) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem world_rel {k : ℕ} (r : (ℒₛₑₜ).Rel k) (t : Fin k → SetTheorySemiterm ℕ n)
    (e : Fin n → World C) (ε : ℕ → World C) :
    Tarski.Structure.rel (L := ℒₛₑₜ) r (fun i => (t i).val e ε) ↔
    Tarski.Structure.rel (L := ℒₛₑₜ) r
      (fun i => (t i).val (fun j => (e j).val) (fun j => (ε j).val)) := by
  cases r with
  | eq =>
    change (t 0).val e ε = (t 1).val e ε ↔ _
    rw [world_eq,world_val,world_val]
    exact Iff.rfl
  | mem =>
    change ((t 0).val e ε).val ∈ ((t 1).val e ε).val ↔ _
    rw [world_val,world_val]
    exact Iff.rfl

theorem eval_iff_sat (φ : SetTheorySemiproposition n)
    (e : Fin n → World C) (ε : ℕ → World C) :
    Semiformula.Eval e ε φ ↔ Sat C φ (fun i => (e i).val) (fun j => (ε j).val) := by
  induction φ with
  | verum | falsum => exact Iff.rfl
  | rel r t => exact world_rel r t e ε
  | nrel r t => exact not_congr (world_rel r t e ε)
  | and _ _ l r => exact and_congr (l e) (r e)
  | or _ _ l r => exact or_congr (l e) (r e)
  | all φ ih =>
    change (∀ x : World C, Semiformula.Eval (x :> e) ε φ) ↔ _
    rw [Sat]
    simp only [ih,world_cons]
    constructor
    · intro h x hx
      exact h ⟨x,hx⟩
    intro h x
    exact h x.val x.property
  | exs φ ih =>
    change (∃ x : World C, Semiformula.Eval (x :> e) ε φ) ↔ _
    rw [Sat]
    simp only [ih,world_cons]
    constructor
    · rintro ⟨x,h⟩
      exact ⟨x.val,x.property,h⟩
    rintro ⟨x,hx,h⟩
    exact ⟨⟨x,hx⟩,h⟩

open Language

theorem term_def (t : SetTheorySemiterm ℕ n) (e : (Fin m → V) → Fin n → V)
    (ε : ℕ → V) (he : ∀ i, (ℒₛₑₜ).DefinableFunction (fun v => e v i)) :
    (ℒₛₑₜ).DefinableFunction (fun v => t.val (e v) ε) := by
  cases t with
  | bvar i => exact he i
  | fvar i => exact DefinableFunction.const (ε i)
  | func f _ => exact Empty.elim f

theorem atom_def {k : ℕ} (r : (ℒₛₑₜ).Rel k) (t : Fin k → SetTheorySemiterm ℕ n)
    (e : (Fin m → V) → Fin n → V) (ε : ℕ → V)
    (he : ∀ i, (ℒₛₑₜ).DefinableFunction (fun v => e v i)) :
    (ℒₛₑₜ).Definable (fun v => Tarski.Structure.rel (L := ℒₛₑₜ) r
      (fun i => (t i).val (e v) ε)) := by
  cases r with
  | eq => exact DefinableRel.comp (P := Eq) (term_def (t 0) e ε he) (term_def (t 1) e ε he)
  | mem =>
    exact DefinableRel.comp (P := Membership.mem)
      (term_def (t 1) e ε he) (term_def (t 0) e ε he)

theorem cons_def (e : (Fin m → V) → Fin n → V)
    (he : ∀ i, (ℒₛₑₜ).DefinableFunction (fun v => e v i)) (i : Fin (n+1)) :
    (ℒₛₑₜ).DefinableFunction (fun v : Fin (m+1) → V => (v 0 :> e (v ·.succ)) i) := by
  cases i using Fin.cases with
  | zero => exact DefinableFunction.projection 0
  | succ i =>
    exact DefinableFunction.substitution (f := fun j => fun v : Fin (m+1) → V => v j.succ)
      (he i) (fun j => DefinableFunction.projection j.succ)

/-- Each fixed formula gives an ambient definable predicate on tuples.
The tuple length grows by one when passing under a binder. -/
theorem sat_def_vec (defC : ℒₛₑₜ-predicate C) (φ : SetTheorySemiproposition n)
    (e : (Fin m → V) → Fin n → V) (ε : ℕ → V)
    (he : ∀ i, (ℒₛₑₜ).DefinableFunction (fun v => e v i)) :
    (ℒₛₑₜ).Definable (fun v => Sat C φ (e v) ε) := by
  induction φ generalizing m with
  | verum => exact Definable.const True
  | falsum => exact Definable.const False
  | rel r t => exact atom_def r t e ε he
  | nrel r t => exact Definable.not (atom_def r t e ε he)
  | and _ _ l r => exact Definable.and (l e he) (r e he)
  | or _ _ l r => exact Definable.or (l e he) (r e he)
  | all φ ih =>
    apply Definable.all (R := fun v x => C x → Sat C φ (x :> e v) ε)
    exact Definable.imp (DefinablePred.comp (P := C) (DefinableFunction.projection 0))
      (ih (fun v => v 0 :> e (v ·.succ)) (cons_def e he))
  | exs φ ih =>
    apply Definable.exs (R := fun v x => C x ∧ Sat C φ (x :> e v) ε)
    exact Definable.and (DefinablePred.comp (P := C) (DefinableFunction.projection 0))
      (ih (fun v => v 0 :> e (v ·.succ)) (cons_def e he))

theorem sat_def (defC : ℒₛₑₜ-predicate C) (φ : SetTheorySemiproposition n)
    (e : V → V → Fin n → V) (ε : ℕ → V)
    (he : ∀ i, ℒₛₑₜ-function₂ (fun x y => e x y i)) :
    ℒₛₑₜ-relation (fun x y => Sat C φ (e x y) ε) :=
  sat_def_vec (m := 2) defC φ (fun v => e (v 0) (v 1)) ε he

theorem sat_def_pred (defC : ℒₛₑₜ-predicate C) (φ : SetTheorySemiproposition n)
    (e : V → Fin n → V) (ε : ℕ → V)
    (he : ∀ i, ℒₛₑₜ-function₁ (fun x => e x i)) :
    ℒₛₑₜ-predicate (fun x => Sat C φ (e x) ε) :=
  sat_def_vec (m := 1) defC φ (fun v => e (v 0)) ε he

theorem sat_def_assignment (defC : ℒₛₑₜ-predicate C) (φ : SetTheorySemiproposition n)
    (ε : ℕ → V) : (ℒₛₑₜ).Definable (fun v => Sat C φ v ε) :=
  sat_def_vec defC φ id ε (fun i => DefinableFunction.projection i)

end Cardinals.Triples.Construct
end
