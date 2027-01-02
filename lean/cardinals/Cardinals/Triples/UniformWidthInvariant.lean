module

public import Cardinals.Triples.UniformWidthLaw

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

variable {n v e p t c a k : V} {C : Bootstrapping.Semiformula V ℒₛₑₜ 0}

def rawFrame (T : SetTheory) [T.Presentation 𝚺 1] (c n v e : V) :=
  IsSemitermVec ℒₛₑₜ n 0 v ∧ Provable T (imp ℒₛₑₜ c (atOne dom0 e).val) ∧
    ∀ j < n, ∃ y, v.[j] = ^&y ∧
      Provable T (imp ℒₛₑₜ c (atOne dom0 y ⋏ reads j y e).val)

theorem frame_iff : Frame T C n v e ↔ rawFrame T C.val n v e := by
  simp only [rawFrame, ← Bootstrapping.Semiformula.val_imp, ← tprovable_iff_provable]
  exact ⟨fun f => ⟨f.typed,f.dom,f.get⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

def body (hp : (ℒₒᵣ).IsSemisentence n p) (hv : Vars n v) : Frm 0 :=
  ⟨subst ℒₛₑₜ v (direct n p), (direct_typed hp.isSemiformula).subst (hv.typed _)⟩

@[simp] theorem shift_body (hp : (ℒₒᵣ).IsSemisentence n p) (hv : Vars n v) :
    (body hp hv).shift = body hp hv.up := by
  apply Bootstrapping.Semiformula.ext
  exact (shift_substs (direct_typed hp.isSemiformula) (hv.typed 0)).trans
    (by rw [(direct_closed hp).shift_eq]; rfl)

def graphAt (ht : IsSemiterm ℒₒᵣ n t) (hv : Vars n v) := hole (term_typed ht) hv

theorem shift_graphAt (ht : IsSemiterm ℒₒᵣ n t) (s : termShift ℒₒᵣ t = t) (hv : Vars n v) :
    (graphAt ht hv).shift = graphAt ht hv.up := shift_hole (term_closed ht s) hv

/-- All quantified arguments are elements of the arithmetic model.
c codes the common proof context, v the substitution, e the assignment
slot, a the code slot, and k the result slot. -/
def GoodTerm (T : SetTheory) [T.Presentation 𝚺 1] (t : V) :=
  ∀ n c v e a k : V,
    (IsSemiterm ℒₒᵣ n t ∧ termShift ℒₒᵣ t = t ∧ IsSemiformula ℒₛₑₜ 0 c ∧
      rawFrame T c n v e ∧ Provable T (imp ℒₛₑₜ c (numAt t a).val) ∧
      Provable T (imp ℒₛₑₜ c (atOne dom0 k).val)) →
    Provable T (imp ℒₛₑₜ c (Bootstrapping.iff ℒₛₑₜ
      (subst ℒₛₑₜ (^&k ∷ v) (term n t)) (atThree valueAt k e a).val))

def Good (T : SetTheory) [T.Presentation 𝚺 1] (p : V) :=
  ∀ n c v e a : V,
    ((ℒₒᵣ).IsSemisentence n p ∧ IsBounded p ∧ IsSemiformula ℒₛₑₜ 0 c ∧
      rawFrame T c n v e ∧ Provable T (imp ℒₛₑₜ c (numAt p a).val) ∧
      Provable T (imp ℒₛₑₜ c (subst ℒₛₑₜ v (direct n p)))) →
    Provable T (imp ℒₛₑₜ c (atTwo truthAt e a).val)

theorem GoodTerm.use (g : GoodTerm T t) (ht : IsSemiterm ℒₒᵣ n t)
    (s : termShift ℒₒᵣ t = t) (f : Frame T C n v e)
    (ha : U ⊢ C 🡒 numAt t a) (hk : U ⊢ C 🡒 atOne dom0 k) :
    U ⊢ C 🡒 (atVar (graphAt ht f.vars) k 🡘 atThree valueAt k e a) := by
  rw [tprovable_iff_provable, Bootstrapping.Semiformula.val_imp,
    Bootstrapping.Semiformula.val_iff, graphAt, hole_at]
  exact g n C.val v e a k ⟨ht,s,C.isSemiformula_zero,frame_iff.mp f,
    tprovable_iff_provable.mp ha,tprovable_iff_provable.mp hk⟩

theorem GoodTerm.make
    (g : ∀ {n v e a k : V} {C : Frm 0} (ht : IsSemiterm ℒₒᵣ n t),
      termShift ℒₒᵣ t = t → ∀ f : Frame T C n v e,
      (U ⊢ C 🡒 numAt t a) → (U ⊢ C 🡒 atOne dom0 k) →
      U ⊢ C 🡒 (atVar (graphAt ht f.vars) k 🡘 atThree valueAt k e a)) : GoodTerm T t := by
  rintro n c v e a k ⟨ht,s,hc,hf,ha,hk⟩
  let C : Frm 0 := ⟨c,by simpa using hc⟩
  have f : Frame T C n v e := frame_iff.mpr hf
  have h := g (a := a) (k := k) ht s f (tprovable_iff_provable.mpr ha) (tprovable_iff_provable.mpr hk)
  rw [tprovable_iff_provable, Bootstrapping.Semiformula.val_imp,
    Bootstrapping.Semiformula.val_iff, graphAt, hole_at] at h
  exact h

theorem Good.use (g : Good T p) (hp : (ℒₒᵣ).IsSemisentence n p) (hb : IsBounded p)
    (f : Frame T C n v e) (ha : U ⊢ C 🡒 numAt p a) (hd : U ⊢ C 🡒 body hp f.vars) :
    U ⊢ C 🡒 atTwo truthAt e a :=
  tprovable_iff_provable.mpr (g n C.val v e a ⟨hp,hb,C.isSemiformula_zero,frame_iff.mp f,
    tprovable_iff_provable.mp ha,tprovable_iff_provable.mp hd⟩)

theorem Good.make
    (g : ∀ {n v e a : V} {C : Frm 0} (hp : (ℒₒᵣ).IsSemisentence n p),
      IsBounded p → ∀ f : Frame T C n v e, (U ⊢ C 🡒 numAt p a) →
      (U ⊢ C 🡒 body hp f.vars) → U ⊢ C 🡒 atTwo truthAt e a) : Good T p := by
  rintro n c v e a ⟨hp,hb,hc,hf,ha,hd⟩
  let C : Frm 0 := ⟨c,by simpa using hc⟩
  have f : Frame T C n v e := frame_iff.mpr hf
  exact tprovable_iff_provable.mp (g (a := a) hp hb f
    (tprovable_iff_provable.mpr ha) (tprovable_iff_provable.mpr hd))

end Cardinals.Triples.UniformWidth
end
