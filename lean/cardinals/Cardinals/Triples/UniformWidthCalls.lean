module

public import Cardinals.Triples.UniformWidthSubst

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega
open Cardinals.Triples.UniformOmega
namespace Cardinals.Triples.UniformWidth
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {T : SetTheory} [T.Presentation 𝚺 1]

open Entailment
local notation "U" => Theory.internalize V T
local notation "Frm" => Bootstrapping.Semiformula V ℒₛₑₜ
local notation "bv'" => Bootstrapping.Semiterm.bvar
local notation "fv'" => Bootstrapping.Semiterm.fvar

open scoped Cardinals.Triples.Internal
open Bootstrapping.Arithmetic

variable {n m v w p a b r : V}

private theorem slot_open (d i : ℕ) (hp : IsSemiformula ℒₛₑₜ (n+1) p)
    (hv : Vars n v) (hw : IsSemitermVec ℒₛₑₜ (n+↑d) 2 w)
    (hi : (i : V) < n+↑d) (h : w.[i] = ^#(i : V))
    (ht : ∀ j < n, w.[j+↑d] = v.[j]) :
    subst ℒₛₑₜ w (argument d i n p) = subst ℒₛₑₜ (^#(i : V) ∷ v) p := by
  have g := slots_typed (L := ℒₛₑₜ) d hi
  rw [argument, substs_substs hp hw g]
  congr 1
  apply nth_ext' (n+1) (len_termSubstVec g.isUTerm) (by simp [hv.1])
  intro j hj
  rw [nth_termSubstVec g.isUTerm hj]
  rcases zero_or_succ j with rfl | ⟨k,rfl⟩
  · simp [slots,h]
  have hk : k < n := by simpa using hj
  rw [slots,nth_adjoin_succ,nth_offset d n k hk,termSubst_bvar,ht k hk,nth_adjoin_succ]

private theorem dom_one :
    (⌜dom1⌝ : V) = subst ℒₛₑₜ ?[^#1] ⌜dom0⌝ := by
  let P : SetTheorySemisentence 1 := Rewriting.emb translation.domain.sentence
  have h : (⌜dom0⌝ : V) = ⌜P⌝ := by
    change (⌜P ⇜ ![#0]⌝ : V) = _
    rw [subst_quote]
    exact subst_eq_self (Sentence.quote_isSemiformul₁ P) (by simp) (by simp)
  rw [h]
  rw [← Nat.cast_one (R := V)]
  exact subst_quote (V := V) (m := 2) P ![#1]

private theorem bind_open (d : ℕ) (hv : Vars n v) (hw : Vars m w)
    (ha : IsSemiformula ℒₛₑₜ (n+1) a) (hb : IsSemiformula ℒₛₑₜ (n+1) b)
    (eq : n + ↑d = m+1+1) (hr : IsSemiformula ℒₛₑₜ (n+↑d) r)
    (ht : ∀ j < n, (^#0 ∷ ^#1 ∷ w).[j+↑d] = v.[j]) (R : Frm 2)
    (hR : subst ℒₛₑₜ (^#0 ∷ ^#1 ∷ w) r = R.val) :
    subst ℒₛₑₜ w (bindPair (premises d n a b) r) =
      (call (hole ha hv) (hole hb hv) R).val := by
  have h2 : (2 : V) ≤ n + ↑d := by rw [eq, ← one_add_one_eq_two]; simp
  have h1 : (1 : V) < n+↑d := lt_of_lt_of_le (by simp) h2
  have h0 : (0 : V) < n+↑d := lt_trans (by simp) h1
  have hu : IsSemitermVec ℒₛₑₜ (n+↑d) 2 (^#0 ∷ ^#1 ∷ w) := by
    rw [eq]
    exact IsSemitermVec.cons_iff.mpr ⟨by simp,IsSemitermVec.cons_iff.mpr ⟨by simp,hw.typed _⟩⟩
  have hA := (argument_typed (d := d) (i := 0) (by simpa using h0) ha).isUFormula
  have hB := (argument_typed (d := d) (i := 1) (by simpa using h1) hb).isUFormula
  have hD := Sentence.quote_isUFormula (V := V) dom0
  have hE := Sentence.quote_isUFormula (V := V) dom1
  have g := premises_typed d h2 ha hb
  have u := (IsSemiformula.imp.mpr ⟨g,hr⟩).isUFormula
  have q : IsSemiformula ℒₛₑₜ 2 (⌜dom1⌝ : V) := by simpa using Sentence.quote_isSemiformula dom1
  rw [bindPair,substs_all (by simp [u]),substs_all u,hw.qq,imp,
    substs_or g.isUFormula.neg hr.isUFormula,substs_neg g hu,hR,premises,
    substs_and (by simp [hD,hA]) (by simp [hE,hB]),substs_and hD hA,
    substs_and (by simp [hE,hB]) (by simp),substs_and hE hB,substs_verum,
    shrink_one (Sentence.quote_isSemiformul₁ dom0) hu h0,shrink_two q hu h1,
    nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero,
    subst_eq_self q (by simp) (by simp [lt_two_iff_le_one,le_one_iff_eq_zero_or_one]),
    slot_open d 0 ha hv hu (by simpa using h0) (by simp) ht,
    slot_open d 1 hb hv hu (by simpa using h1) (by simp) ht,dom_one]
  simp only [call, Bootstrapping.Semiformula.val_all,Bootstrapping.Semiformula.val_imp,
    Bootstrapping.Semiformula.val_and,Bootstrapping.Semiformula.val_substs,
    Bootstrapping.Semiformula.val_verum, hole, Nat.cast_zero, Nat.cast_one, imp]
  change _ = ^∀ (^∀ (imp ℒₛₑₜ
    ((subst ℒₛₑₜ ?[^#0] ⌜dom0⌝ ^⋏ subst ℒₛₑₜ ?[^#0] (subst ℒₛₑₜ (qVec ℒₛₑₜ v) a)) ^⋏
    ((subst ℒₛₑₜ ?[^#((1 : ℕ) : V)] ⌜dom0⌝ ^⋏ subst ℒₛₑₜ ?[^#((1 : ℕ) : V)] (subst ℒₛₑₜ (qVec ℒₛₑₜ v) b)) ^⋏ ^⊤)) R.val))
  rw [Nat.cast_one,hv.opening ha (m := 2) (by simp),hv.opening hb (m := 2) (by simp)]
  rfl

theorem binary_open (hv : Vars n v) (ha : IsSemiformula ℒₛₑₜ (n+1) a)
    (hb : IsSemiformula ℒₛₑₜ (n+1) b) (k : V) (f : (ℒₒᵣ).Func 2) :
    subst ℒₛₑₜ (^&k ∷ v) (bindPair (premises 3 n a b) ⌜operation f⌝) =
      (call (hole ha hv) (hole hb hv) (applyOp (operation f) k)).val := by
  have e : n + ↑(3 : ℕ) = n+1+1+1 := by
    simp [← add_assoc, ← one_add_one_eq_two, ← two_add_one_eq_three]
  have h : IsSemiformula ℒₛₑₜ (2+1) (⌜operation f⌝ : V) := by
    simpa [two_add_one_eq_three] using Sentence.quote_isSemiformula (V := V) (operation f)
  refine bind_open 3 hv (hv.cons k) ha hb e
    ⟨h.isUFormula,h.bv_le.trans (by rw [e,← one_add_one_eq_two]; simp)⟩ ?_ _ ?_
  · intro j _
    simp [← add_assoc, ← one_add_one_eq_two, ← two_add_one_eq_three]
  have g : IsSemitermVec ℒₛₑₜ (n+1+1+1) 2 (^#0 ∷ ^#1 ∷ ^&k ∷ v) :=
    IsSemitermVec.cons_iff.mpr ⟨by simp,IsSemitermVec.cons_iff.mpr ⟨by simp,(hv.cons k).typed _⟩⟩
  rw [shrink_three h g (by rw [← one_add_one_eq_two]; simp)]
  simp only [nth_adjoin_zero,nth_adjoin_one,nth_adjoin_two]
  change _ = subst ℒₛₑₜ ?[^#0,^#((1 : ℕ) : V),^&k] ⌜operation f⌝
  rw [Nat.cast_one]

theorem relation_open (hv : Vars n v) (ha : IsSemiformula ℒₛₑₜ (n+1) a)
    (hb : IsSemiformula ℒₛₑₜ (n+1) b) (s : (ℒₒᵣ).Rel 2) :
    subst ℒₛₑₜ v (bindPair (premises 2 n a b) ⌜relation s⌝) =
      (call (hole ha hv) (hole hb hv) ⌜relation s⌝).val := by
  have e : n + ↑(2 : ℕ) = n+1+1 := by simp [← add_assoc, ← one_add_one_eq_two]
  have h : IsSemiformula ℒₛₑₜ 2 (⌜relation s⌝ : V) := by
    simpa using Sentence.quote_isSemiformula (V := V) (relation s)
  refine bind_open 2 hv hv ha hb e ⟨h.isUFormula,h.bv_le.trans (by simp)⟩ ?_ _ ?_
  · intro j _
    simp [← add_assoc, ← one_add_one_eq_two]
  have g : IsSemitermVec ℒₛₑₜ (n+1+1) 2 (^#0 ∷ ^#1 ∷ v) :=
    IsSemitermVec.cons_iff.mpr ⟨by simp,IsSemitermVec.cons_iff.mpr ⟨by simp,hv.typed _⟩⟩
  rw [shrink_two h g (by simp),nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero]
  exact subst_eq_self h (by simp) (by simp [lt_two_iff_le_one,le_one_iff_eq_zero_or_one])

end Cardinals.Triples.UniformWidth
end
