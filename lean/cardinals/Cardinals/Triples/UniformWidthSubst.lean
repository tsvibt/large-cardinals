module

public import Cardinals.Triples.UniformWidthFrame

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

variable {n v p m w a b : V}

/-- A raw substitution vector of set-variable codes. -/
def Vars (n v : V) := len v = n ∧ ∀ j < n, ∃ y, v.[j] = ^&y

theorem Frame.vars {C : Frm 0} {e : V} (f : Frame T C n v e) : Vars n v :=
  ⟨f.typed.lh,fun j h => (f.get j h).imp fun _ H => H.1⟩

theorem Vars.typed (h : Vars n v) (m : V) : IsSemitermVec ℒₛₑₜ n m v := by
  refine IsSemitermVec.iff.mpr ⟨h.1,fun j hj => ?_⟩
  obtain ⟨y,r⟩ := h.2 j hj
  simp [r]

theorem Vars.cons (h : Vars n v) (y : V) : Vars (n+1) (^&y ∷ v) := by
  refine ⟨by simp [h.1],fun j hj => ?_⟩
  rcases zero_or_succ j with rfl | ⟨i,rfl⟩
  · exact ⟨y, by simp⟩
  rw [nth_adjoin_succ]
  exact h.2 i (by simpa using hj)

theorem Vars.up (h : Vars n v) : Vars n (UniformWidth.up n v) := by
  have hv := (h.typed 0).isUTerm
  refine ⟨len_termShiftVec hv,fun j hj => ?_⟩
  obtain ⟨y,r⟩ := h.2 j hj
  exact ⟨y+1,by rw [UniformWidth.up, nth_termShiftVec hv hj, r, termShift_fvar]⟩

theorem Vars.q (h : Vars n v) : qVec ℒₛₑₜ v = ^#0 ∷ v := by
  unfold qVec
  rw [h.1]
  congr 1
  apply nth_ext' n (len_termBShiftVec (h.typed 0).isUTerm) h.1
  intro j hj
  obtain ⟨y,r⟩ := h.2 j hj
  rw [nth_termBShiftVec (h.typed 0).isUTerm hj,r,termBShift_fvar]

theorem Vars.qq (h : Vars n v) :
    qVec ℒₛₑₜ (qVec ℒₛₑₜ v) = ^#0 ∷ ^#1 ∷ v := by
  have e : termBShiftVec ℒₛₑₜ n v = v := by
    apply nth_ext' n (len_termBShiftVec (h.typed 0).isUTerm) h.1
    intro j hj
    obtain ⟨y,r⟩ := h.2 j hj
    rw [nth_termBShiftVec (h.typed 0).isUTerm hj,r,termBShift_fvar]
  rw [h.q, qVec, len_adjoin, h.1, termBShiftVec_cons (by simp) (h.typed 0).isUTerm,e]
  simp

theorem Vars.opening (h : Vars n v) (hp : IsSemiformula ℒₛₑₜ (n+1) p)
    {r : V} (hr : IsSemiterm ℒₛₑₜ m r) :
    subst ℒₛₑₜ ?[r] (subst ℒₛₑₜ (qVec ℒₛₑₜ v) p) = subst ℒₛₑₜ (r ∷ v) p := by
  have g : IsSemitermVec ℒₛₑₜ (n+1) 1 (qVec ℒₛₑₜ v) := by
    rw [h.q]
    exact IsSemitermVec.cons_iff.mpr ⟨by simp,h.typed 1⟩
  rw [substs_substs hp (IsSemitermVec.singleton.mpr hr) g,h.q,
    termSubstVec_cons (by simp) (h.typed 1).isUTerm, termSubst_bvar, nth_adjoin_zero]
  have hv := (h.typed 1).isUTerm
  suffices termSubstVec ℒₛₑₜ n ?[r] v = v by rw [this]
  apply nth_ext' n (len_termSubstVec hv) h.1
  intro j hj
  obtain ⟨y,s⟩ := h.2 j hj
  rw [nth_termSubstVec hv hj,s,termSubst_fvar]

/-- Retain the new bound variable, then open it at a free slot. -/
def hole (hp : IsSemiformula ℒₛₑₜ (n+1) p) (hv : Vars n v) : Frm 1 :=
  ⟨subst ℒₛₑₜ (qVec ℒₛₑₜ v) p, hp.subst (by
    rw [hv.q]
    exact IsSemitermVec.cons_iff.mpr ⟨by simp,hv.typed _⟩)⟩

theorem hole_at (hp : IsSemiformula ℒₛₑₜ (n+1) p) (hv : Vars n v) (k : V) :
    (atVar (hole hp hv) k).val = subst ℒₛₑₜ (^&k ∷ v) p :=
  hv.opening hp (m := 0) (r := ^&k) (by simp)

theorem shift_hole (hp : (ℒₛₑₜ).IsSemisentence (n+1) p) (hv : Vars n v) :
    (hole hp.isSemiformula hv).shift = hole hp.isSemiformula hv.up := by
  apply Bootstrapping.Semiformula.ext
  have g := (hv.typed 0).qVec
  exact (shift_substs hp.isSemiformula g).trans (by rw [termShift_qVec (hv.typed 0),hp.shift_eq]; rfl)

theorem shrink_one (hp : IsSemiformula ℒₛₑₜ 1 p)
    (hw : IsSemitermVec ℒₛₑₜ m n w) (hm : 0 < m) :
    subst ℒₛₑₜ w p = subst ℒₛₑₜ ?[w.[0]] p := by
  have e := substs_substs hp hw (v := ?[^#0]) (by simp [hm])
  rw [subst_eq_self hp (by simp) (by simp), termSubstVec_cons₁ (by simp),termSubst_bvar] at e
  exact e

theorem shrink_two (hp : IsSemiformula ℒₛₑₜ 2 p)
    (hw : IsSemitermVec ℒₛₑₜ m n w) (hm : 1 < m) :
    subst ℒₛₑₜ w p = subst ℒₛₑₜ ?[w.[0],w.[1]] p := by
  have e := substs_substs hp hw (v := ?[^#0,^#1]) (by simp [hm,lt_trans zero_lt_one hm])
  rw [subst_eq_self hp (by simp) (by simp [lt_two_iff_le_one,le_one_iff_eq_zero_or_one]),
    termSubstVec_cons₂ (by simp) (by simp),termSubst_bvar,termSubst_bvar] at e
  exact e

theorem shrink_three (hp : IsSemiformula ℒₛₑₜ (2+1) p)
    (hw : IsSemitermVec ℒₛₑₜ m n w) (hm : 2 < m) :
    subst ℒₛₑₜ w p = subst ℒₛₑₜ ?[w.[0],w.[1],w.[2]] p := by
  have h1 : (1 : V) < m := lt_trans (by simp) hm
  have e := substs_substs hp hw (v := ?[^#0,^#1,^#2])
    (IsSemitermVec.cons_iff.mpr ⟨by simp [lt_trans zero_lt_one h1],by simp [h1,hm]⟩)
  have id : subst ℒₛₑₜ ?[^#0,^#1,^#2] p = p := by
    apply subst_eq_self hp (IsSemitermVec.cons_iff.mpr ⟨by simp,by simp⟩)
    intro j hj
    rcases (lt_succ_iff_le.mp hj).lt_or_eq with ht | rfl
    · rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp ht) with rfl | rfl <;> simp
    · simp
  rw [id, termSubstVec_cons (by simp) (by simp),termSubstVec_cons₂ (by simp) (by simp),
    termSubst_bvar,termSubst_bvar,termSubst_bvar] at e
  exact e

end Cardinals.Triples.UniformWidth
end
