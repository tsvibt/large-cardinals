module

public import Cardinals.Triples.UniformWidthVector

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

/-- A slot y names entry [j] of the assignment in slot e. -/
def reads (j y e : V) : Frm 0 :=
  ∀¹ (numberFormula j 🡒 (⌜entry⌝ : Frm 3).subst ![fv' y,fv' e,bv' 0])

@[simp] theorem shift_reads (j y e : V) :
    (reads j y e).shift = reads j (y+1) (e+1) := by
  simp [reads, number_shift, Bootstrapping.Semiformula.shift_substs, closed_shift]

variable {C B : Bootstrapping.Semiformula V ℒₛₑₜ 0} {n v e x d j i y : V}

theorem read_at (h : U ⊢ C 🡒 reads j y e) (hj : U ⊢ C 🡒 numAt j i) :
    U ⊢ C 🡒 atThree entry y e i := by
  have g := Nonempty.map (fun s => TProof.specializeWithCtxAux s (fv' i)) h
  have g' : U ⊢ C 🡒 numAt j i 🡒 atThree entry y e i := by
    simpa [numAt, atThree, Bootstrapping.Semiformula.substs_substs] using! g
  exact C_trans (CK_of_C_of_C C_id hj) (CK_of_CC g')

theorem read_zero (base : 𝗭 ⊆ T) (hc : U ⊢ C 🡒 cell d x e) :
    U ⊢ C 🡒 reads 0 x d := by
  apply Nonempty.map (fun s => TProof.generalizeAux s)
  change U ⊢ _ 🡒 _
  have g := TProof.shift! hc
  simp only [Bootstrapping.Semiformula.shift_imp, shift_cell] at g
  simp [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs, number_shift, closed_shift]
  apply CC_of_CK
  exact C_trans (CK_of_C_of_C (C_trans and₁ g) and₂) (head_read base _ _ _ _)

theorem read_succ (base : 𝗭 ⊆ T) (hc : U ⊢ C 🡒 cell d x e)
    (hy : U ⊢ C 🡒 atOne dom0 y) (hr : U ⊢ C 🡒 reads j y e) :
    U ⊢ C 🡒 reads (j+1) y d := by
  apply Nonempty.map (fun s => TProof.generalizeAux s)
  change U ⊢ _ 🡒 _
  simp only [Bootstrapping.Semiformula.free, Bootstrapping.Semiformula.shift_imp,
    Bootstrapping.Semiformula.shift_substs, closed_shift, number_shift,
    Bootstrapping.Semiformula.substs_imp]
  apply CC_of_CK
  change U ⊢ C.shift ⋏ numAt (j+1) 0 🡒 _
  apply withPred j 0 and₂
  have g := TProof.shift! (TProof.shift! (CK_of_C_of_C hc (CK_of_C_of_C hy hr)))
  simp only [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_and,
    shift_cell, shift_one, shift_reads] at g
  simp [Bootstrapping.Semiformula.shift_substs, Bootstrapping.Semiformula.substs_substs,
    closed_shift]
  refine C_trans ?_ (tail_read base (d+1+1) (x+1+1) (e+1+1) (y+1+1) 0 1)
  refine C_trans (CK_of_C_of_C (C_trans (C_trans and₁ and₁) g) and₂) ?_
  exact CK_of_C_of_C (C_trans and₁ and₁)
    (CK_of_C_of_C (CK_of_C_of_C (C_trans and₁ (C_trans and₂ and₁))
      (C_trans and₂ (C_trans and₁ (numAt_mem base _ _))))
      (CK_of_C_of_C (read_at (C_trans and₁ (C_trans and₂ and₂)) (C_trans and₂ and₁))
        (C_trans and₂ and₂)))

/-- The substitution vector v consists of set-language free variables.
The context proves that each is in ω and agrees with the corresponding
entry of the arithmetic vector named by e. No restriction on its tail. -/
structure Frame (T : SetTheory) [T.Presentation 𝚺 1] (C : Frm 0) (n v e : V) : Prop where
  typed : IsSemitermVec ℒₛₑₜ n 0 v
  dom : Theory.internalize V T ⊢ C 🡒 atOne dom0 e
  get : ∀ j < n, ∃ y, v.[j] = ^&y ∧
    Theory.internalize V T ⊢ C 🡒 (atOne dom0 y ⋏ reads j y e)

def up (n v : V) := termShiftVec ℒₛₑₜ n v

theorem Frame.weaken (f : Frame T C n v e) (h : U ⊢ B 🡒 C) : Frame T B n v e where
  typed := f.typed
  dom := C_trans h f.dom
  get j hj := by
    obtain ⟨y,r,s⟩ := f.get j hj
    exact ⟨y,r,C_trans h s⟩

theorem Frame.shift (f : Frame T C n v e) : Frame T C.shift n (up n v) (e+1) where
  typed := f.typed.termShiftVec
  dom := by simpa only [Bootstrapping.Semiformula.shift_imp, shift_one] using TProof.shift! f.dom
  get j hj := by
    obtain ⟨y,r,s⟩ := f.get j hj
    exact ⟨y+1, by rw [up, nth_termShiftVec f.typed.isUTerm hj, r, termShift_fvar],
      by simpa only [Bootstrapping.Semiformula.shift_imp, Bootstrapping.Semiformula.shift_and,
        shift_one, shift_reads] using TProof.shift! s⟩

theorem Frame.cons (base : 𝗭 ⊆ T) (f : Frame T C n v e) (hc : U ⊢ C 🡒 cell d x e) :
    Frame T C (n+1) (^&x ∷ v) d where
  typed := IsSemitermVec.cons_iff.mpr ⟨by simp,f.typed⟩
  dom := C_trans hc (C_trans and₁ (C_trans and₁ and₁))
  get i hi := by
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · exact ⟨x,by simp,CK_of_C_of_C (C_trans hc (C_trans and₁ (C_trans and₁ and₂)))
        (read_zero base hc)⟩
    obtain ⟨y,r,s⟩ := f.get j (by simpa using hi)
    exact ⟨y, by rw [nth_adjoin_succ,r], CK_of_C_of_C (C_trans s and₁)
      (read_succ base hc (C_trans s and₁) (C_trans s and₂))⟩

theorem Frame.empty (h : U ⊢ C 🡒 atOne dom0 e) : Frame T C 0 0 e :=
  ⟨by simp,h,by simp⟩

end Cardinals.Triples.UniformWidth
end
