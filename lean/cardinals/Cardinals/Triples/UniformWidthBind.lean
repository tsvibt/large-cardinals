module

public import Cardinals.Triples.UniformWidthBoolean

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

variable {n p v x e a : V} {C : Bootstrapping.Semiformula V ℒₛₑₜ 0}

def consExit : SetTheorySentence :=
  ∀¹ ∀¹ ∀¹ ∀¹ ((((((dom0 ⇜ ![#0]) ⋏ (dom0 ⇜ ![#1])) ⋏ (dom0 ⇜ ![#2])) ⋏
    (consGraph ⇜ ![#0,#1,#2])) ⋏ ((dom0 ⇜ ![#3]) ⋏ (truthAt ⇜ ![#0,#3]))) 🡒
    (afterCons ⇜ ![#1,#2,#3]))

theorem exit_cons (base : 𝗭 ⊆ T) (d x e a : V) :
    U ⊢ (cell d x e ⋏ (atOne dom0 a ⋏ atTwo truthAt d a)) 🡒 atThree afterCons x e a := by
  have th : 𝗭 ⊢ consExit := by
    apply SetTheory.complete.{0}
    intro M _ _ _
    let W : World := ⟨M,inferInstance,inferInstance,inferInstance⟩
    simp [consExit, dom0, show translation.domain = Omega.domain from rfl, Omega.domain,
      Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq]
    intro p y u v hv hu hy hc hp hs
    let X : W.N := ⟨u,(dom_iff _).mpr hu⟩
    let D : W.N := ⟨v,(dom_iff _).mpr hv⟩
    let E : W.N := ⟨y,(dom_iff _).mpr hy⟩
    let A : W.N := ⟨p,(dom_iff _).mpr hp⟩
    apply (afterCons_iff W X E A).mpr
    rw [← (cons_iff W D X E).mp hc]
    exact (truthAt_iff W D A).mp hs
  have g := internal_provable_of_outer_provable (V := V) (Axiomatized.weakening base th)
  simp only [consExit, LCWQIsoGödelQuote.all, LCWQIsoGödelQuote.imply,
    LCWQIsoGödelQuote.and, typed_sub] at g
  simpa [cell, atOne, atTwo, atThree, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail] using TProof.specialize₄! g (fv' d) (fv' x) (fv' e) (fv' a)

def child (hp : (ℒₒᵣ).IsSemisentence (n+1) p) (hv : Vars n v) :=
  hole (direct_typed hp.isSemiformula) hv

@[simp] theorem shift_child (hp : (ℒₒᵣ).IsSemisentence (n+1) p) (hv : Vars n v) :
    (child hp hv).shift = child hp hv.up := shift_hole (direct_closed hp) hv

theorem child_at (hp : (ℒₒᵣ).IsSemisentence (n+1) p) (hv : Vars n v) (x : V) :
    atVar (child hp hv) x = body hp (hv.cons x) :=
  Bootstrapping.Semiformula.ext (hole_at _ _ _)

/-- Enter the arithmetic assignment x :: e in a fresh slot, shift the
old context, and invoke the induction hypothesis at width n + 1. -/
theorem under_cons (base : 𝗭 ⊆ T) (g : Good T p) (hp : (ℒₒᵣ).IsSemisentence (n+1) p)
    (hb : IsBounded p) (f : Frame T C n v e)
    (ha : U ⊢ C 🡒 numAt p a) (hx : U ⊢ C 🡒 atOne dom0 x)
    (hd : U ⊢ C 🡒 atVar (child hp f.vars) x) : U ⊢ C 🡒 atThree afterCons x e a := by
  apply withCons base hx f.dom
  rw [child_at] at hd
  have h := TProof.shift! (CK_of_C_of_C ha hd)
  simp only [Bootstrapping.Semiformula.shift_imp,Bootstrapping.Semiformula.shift_and,
    shift_numAt,shift_body,shift_three] at h ⊢
  let B := C.shift ⋏ cell 0 (x+1) (e+1)
  have ff := Frame.cons base (f.shift.weaken (B := B) and₁) (d := 0) (x := x+1) and₂
  have hn : U ⊢ B 🡒 numAt p (a+1) := C_trans and₁ (C_trans h and₁)
  refine C_trans (CK_of_C_of_C and₂ (CK_of_C_of_C (C_trans hn (numAt_mem base _ _))
    (g.use hp hb ff hn ?_))) (exit_cons base _ _ _ _)
  have eq : up (n+1) (^&x ∷ v) = ^&(x+1) ∷ up n v := by
    rw [up, termShiftVec_cons (by simp) f.typed.isUTerm,termShift_fvar]; rfl
  have he : body hp (f.vars.cons x).up = body hp ff.vars := by
    apply Bootstrapping.Semiformula.ext
    exact congrArg (fun w => subst ℒₛₑₜ w (direct (n+1) p)) eq
  rw [← he]
  exact C_trans and₁ (C_trans h and₂)

theorem lift_all (base : 𝗭 ⊆ T) (g : Good T p) (hp : (ℒₒᵣ).IsSemisentence (n+1) p)
    (hb : IsBounded p) (f : Frame T C n v e) (ha : U ⊢ C 🡒 numAt p a)
    (hd : U ⊢ C 🡒 ∀¹ ((⌜dom0⌝ : Frm 1) 🡒 child hp f.vars)) :
    U ⊢ C 🡒 ∀¹ ((⌜dom0⌝ : Frm 1) 🡒 vec_nextSat e a) := by
  apply Nonempty.map (fun s => TProof.generalizeAux s)
  change U ⊢ _ 🡒 _
  have h := TProof.shift! hd
  have u := TProof.shift! ha
  simp only [Bootstrapping.Semiformula.shift_imp,Bootstrapping.Semiformula.shift_all,
    shift_numAt,shift_child,closed_shift] at h u
  have d := Nonempty.map (fun s => TProof.specializeWithCtxAux s (fv' 0)) h
  rw [Bootstrapping.Semiformula.substs_imp] at d
  have b := under_cons base g hp hb
    (f.shift.weaken (B := C.shift ⋏ atOne dom0 0) and₁)
    (C_trans and₁ u) (x := 0) and₂ (CK_of_CC d)
  simpa [Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs,vec_nextSat,closed_shift,atThree,atOne]
    using CC_of_CK b

theorem lift_ex (base : 𝗭 ⊆ T) (g : Good T p) (hp : (ℒₒᵣ).IsSemisentence (n+1) p)
    (hb : IsBounded p) (f : Frame T C n v e) (ha : U ⊢ C 🡒 numAt p a)
    (hd : U ⊢ C 🡒 ∃¹ ((⌜dom0⌝ : Frm 1) ⋏ child hp f.vars)) :
    U ⊢ C 🡒 ∃¹ ((⌜dom0⌝ : Frm 1) ⋏ vec_nextSat e a) := by
  refine C_trans (CK_of_C_of_C hd C_id) ?_
  apply CK_of_CC
  apply eliminate
  rw [Bootstrapping.Semiformula.shift_imp,Bootstrapping.Semiformula.shift_exs]
  apply C_swap
  apply CC_of_CK
  refine C_trans ?_ (introduce _ (fv' 0))
  have u := TProof.shift! ha
  simp only [Bootstrapping.Semiformula.shift_imp,shift_numAt] at u
  have b := under_cons base g hp hb
    (f.shift.weaken (B := C.shift ⋏ (atOne dom0 0 ⋏ atVar (child hp f.vars.up) 0)) and₁)
    (C_trans and₁ u) (x := 0) (C_trans and₂ and₁) (C_trans and₂ and₂)
  simpa [Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs,vec_nextSat,closed_shift,atThree,atOne,atVar]
    using CK_of_C_of_C (C_trans and₂ and₁) b

end Cardinals.Triples.UniformWidth
end
