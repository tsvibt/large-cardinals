module

public import Cardinals.Triples.UniformOmegaPair

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega
namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : SetTheory} [T.Presentation 𝚺 1]

open Entailment
local notation "U" => Theory.internalize V T
local notation "Frm" => Bootstrapping.Semiformula V ℒₛₑₜ
local notation "bv'" => Bootstrapping.Semiterm.bvar
local notation "fv'" => Bootstrapping.Semiterm.fvar

private theorem dom_slot {n : ℕ} (i : Fin n) :
    ((⌜dom0⌝ : Frm 1).subst ![bv' i]).val =
      ⌜(translation.domain.operator ![#i] : SetTheorySemisentence n)⌝ := by
  let A : SetTheorySemisentence 1 := Rewriting.emb translation.domain.sentence
  have h : (⌜dom0⌝ : Frm 1) = ⌜A⌝ := by
    change (⌜A ⇜ ![#0]⌝ : Frm 1) = _
    rw [typed_sub]
    exact Bootstrapping.Semiformula.subst_eq_self₁ _
  rw [h]
  exact (subst_quote A ![#i]).symm

private theorem slot_val {n : ℕ} (i j : Fin n) (d : ℕ) (h : j.val = d) (P : Frm 2) :
    (P.subst ![bv' i, bv' j]).val = argument d i.val 1 P.val := by
  have e := offset_val (V := V) (L := ℒₛₑₜ) d (fun _ : Fin 1 => j)
    (by intro k; simp [h])
  rw [Nat.cast_one] at e
  rw [argument, slots, e]
  rfl

def termCall (A B : Frm 2) (f : (ℒₒᵣ).Func 2) : Frm 2 :=
  ∀¹ ∀¹ ((((⌜dom0⌝ : Frm 1).subst ![bv' 0] ⋏ A.subst ![bv' 0, bv' 3]) ⋏
    (((⌜dom0⌝ : Frm 1).subst ![bv' 1] ⋏ B.subst ![bv' 1, bv' 3]) ⋏ ⊤)) 🡒
    (⌜operation f⌝ : Frm 3).subst ![bv' 0, bv' 1, bv' 2])

theorem termCall_val (A B : Frm 2) (f : (ℒₒᵣ).Func 2) :
    (termCall A B f).val =
      bindPair (premises 3 1 A.val B.val) ⌜operation f⌝ := by
  have h : ((⌜operation f⌝ : Frm 3).subst ![bv' 0, bv' 1, bv' 2] : Frm 4).val =
      ⌜operation f⌝ := by
    let P : SetTheorySemisentence 3 := Rewriting.emb (translation.func f).sentence
    change ((⌜P ⇜ ![#2, #0, #1]⌝ : Frm 3).subst _).val = _
    rw [typed_sub, Bootstrapping.Semiformula.substs_substs]
    simpa [Matrix.vecHead, Matrix.vecTail] using!
      (subst_quote (V := V) (m := 3) P ![#2, #0, #1]).symm
  simp only [termCall, Bootstrapping.Semiformula.val_all, Bootstrapping.Semiformula.val_imp,
    Bootstrapping.Semiformula.val_and, h, dom_slot,
    slot_val (n := 4) 0 3 3 rfl, slot_val (n := 4) 1 3 3 rfl]
  simp only [bindPair, premises, dom0, dom1, Semiformula.Operator.operator, subst_quote]
  rfl

theorem termCall_open (A B : Frm 2) (f : (ℒₒᵣ).Func 2) (i k : V) :
    (termCall A B f).subst ![fv' k, fv' i] =
      call (operand A i) (operand B i) (applyOp (operation f) k) := by
  simp [termCall, call, operand, applyOp, SemitermVec.q, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail]

def atomCall (A B : Frm 2) (r : (ℒₒᵣ).Rel 2) : Frm 1 :=
  ∀¹ ∀¹ ((((⌜dom0⌝ : Frm 1).subst ![bv' 0] ⋏ A.subst ![bv' 0, bv' 2]) ⋏
    (((⌜dom0⌝ : Frm 1).subst ![bv' 1] ⋏ B.subst ![bv' 1, bv' 2]) ⋏ ⊤)) 🡒
    (⌜relation r⌝ : Frm 2).subst ![bv' 0, bv' 1])

theorem atomCall_val (A B : Frm 2) (r : (ℒₒᵣ).Rel 2) :
    (atomCall A B r).val =
      bindPair (premises 2 1 A.val B.val) ⌜relation r⌝ := by
  have h : ((⌜relation r⌝ : Frm 2).subst ![bv' 0, bv' 1] : Frm 3).val =
      ⌜relation r⌝ := by
    let P : SetTheorySemisentence 2 := Rewriting.emb (translation.rel r).sentence
    change ((⌜P ⇜ ![#0, #1]⌝ : Frm 2).subst _).val = _
    rw [typed_sub, Bootstrapping.Semiformula.substs_substs]
    simpa [Matrix.vecHead, Matrix.vecTail] using!
      (subst_quote (V := V) (m := 2) P ![#0, #1]).symm
  simp only [atomCall, Bootstrapping.Semiformula.val_all, Bootstrapping.Semiformula.val_imp,
    Bootstrapping.Semiformula.val_and, h, dom_slot,
    slot_val (n := 3) 0 2 2 rfl, slot_val (n := 3) 1 2 2 rfl]
  simp only [bindPair, premises, dom0, dom1, Semiformula.Operator.operator, subst_quote]
  rfl

theorem atomCall_open (A B : Frm 2) (r : (ℒₒᵣ).Rel 2) (i : V) :
    (atomCall A B r).subst ![fv' i] =
      call (operand A i) (operand B i) ⌜relation r⌝ := by
  simp [atomCall, call, operand, SemitermVec.q, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail]
  apply Bootstrapping.Semiformula.subst_eq_self
  intro i
  exact Fin.cases rfl (fun k => by rw [Fin.fin_one_eq_zero k]; rfl) i

end Cardinals.Triples.UniformOmega
end
