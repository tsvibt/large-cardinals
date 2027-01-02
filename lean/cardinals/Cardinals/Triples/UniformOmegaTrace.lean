module

public import Cardinals.Triples.UniformOmegaArithmetic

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

/-! A certificate packages an actual T proof with the standard meaning of
its conclusion. Intermediate numbers disappear under guarded existential
quantifiers. In particular the predicate supplied by a certificate need
not be the same predicate for two different internal inputs. -/
open scoped Cardinals.Triples.Internal

structure World where
  carrier : Type
  sets : SetStructure carrier
  inhabited : Nonempty carrier
  z : carrier↓[ℒₛₑₜ] ⊧* 𝗭

attribute [instance] World.sets World.inhabited World.z

abbrev World.N (W : World) := translation.Model W.carrier
abbrev Test := ∀ W : World, W.N → W.N → W.N → Prop
abbrev Op := ∀ W : World, W.N → W.N → W.N

def Cert (T : SetTheory) [T.Presentation 𝚺 1] (x y z : V) (F : Test) : Prop :=
  ∃ P : SetTheorySemisentence 3, Computes P x y z T ∧
    ∀ (W : World) (a b c : W.N), (W.carrier ⊧/![a.val,b.val,c.val] P) → F W a b c

def Produces (T : SetTheory) [T.Presentation 𝚺 1] (x y z : V) (f : Op) :=
  Cert T x y z (fun W a b c => c = f W a b)

variable {x y z r s : V} {F G H K : Test} {f g h : Op}

theorem Cert.weaken (d : Cert T x y z F) (e : ∀ W a b c, F W a b c → G W a b c) :
    Cert T x y z G := by
  obtain ⟨P, hp, hP⟩ := d
  exact ⟨P, hp, fun W a b c p => e W a b c (hP W a b c p)⟩

theorem Cert.both (d : Cert T x y z F) (e : Cert T x y z G) :
    Cert T x y z (fun W a b c => F W a b c ∧ G W a b c) := by
  obtain ⟨P, hp, hP⟩ := d
  obtain ⟨Q, hq, hQ⟩ := e
  refine ⟨P ⋏ Q, ?_, ?_⟩
  · unfold Computes at *
    rw [← tprovable_iff_provable] at hp hq ⊢
    rw [atThree, LCWQIsoGödelQuote.and, Bootstrapping.Semiformula.substs_and]
    exact CK_of_C_of_C hp hq
  · intro W a b c hpq
    simp only [LogicalConnective.HomClass.map_and] at hpq
    exact ⟨hP W a b c hpq.1, hQ W a b c hpq.2⟩

def joinGraph (P Q R : SetTheorySemisentence 3) : SetTheorySemisentence 3 :=
  ∃¹ ∃¹ (((dom0 ⇜ ![#1]) ⋏ (dom0 ⇜ ![#0])) ⋏
    ((P ⇜ ![#2,#3,#1]) ⋏ ((Q ⇜ ![#2,#3,#0]) ⋏ (R ⇜ ![#1,#0,#4]))))

theorem join_computes (base : 𝗭 ⊆ T) {P Q R : SetTheorySemisentence 3}
    (p : Computes P x y r T) (q : Computes Q x y s T) (d : Computes R r s z T) :
    Computes (joinGraph P Q R) x y z T := by
  rw [Computes, ← tprovable_iff_provable]
  apply withNumber base r
  apply withNumber base s
  simp only [Bootstrapping.Semiformula.shift_and, shift_numAt, shift_three]
  simp only [atThree, joinGraph, LCWQIsoGödelQuote.exs, Bootstrapping.Semiformula.substs_ex]
  refine C_trans ?_ (introduce _ (fv' 1))
  rw [Bootstrapping.Semiformula.substs_ex]
  refine C_trans ?_ (introduce _ (fv' 0))
  simp [LCWQIsoGödelQuote.and, typed_sub, Bootstrapping.Semiformula.substs_substs,
    Matrix.vecHead, Matrix.vecTail, SemitermVec.q]
  apply CK_of_C_of_C
  · exact CK_of_C_of_C (C_trans (C_trans and₁ and₂) (numAt_mem base r 1))
      (C_trans and₂ (numAt_mem base s 0))
  · apply CK_of_C_of_C
    · exact p.use (C_trans and₁ (C_trans and₁ and₁))
        (C_trans and₁ (C_trans and₁ (C_trans and₂ and₁))) (C_trans and₁ and₂)
    · exact CK_of_C_of_C
        (q.use (C_trans and₁ (C_trans and₁ and₁))
          (C_trans and₁ (C_trans and₁ (C_trans and₂ and₁))) and₂)
        (d.use (C_trans and₁ and₂) and₂ (C_trans and₁ (C_trans and₁ (C_trans and₂ and₂))))

theorem Cert.join (base : 𝗭 ⊆ T) (p : Cert T x y r F) (q : Cert T x y s G)
    (d : Cert T r s z H)
    (e : ∀ W a b c u v, F W a b u → G W a b v → H W u v c → K W a b c) :
    Cert T x y z K := by
  obtain ⟨P, hp, hP⟩ := p
  obtain ⟨Q, hq, hQ⟩ := q
  obtain ⟨R, hd, hR⟩ := d
  refine ⟨joinGraph P Q R, join_computes base hp hq hd, ?_⟩
  intro W a b c h
  simp [joinGraph, dom0, show translation.domain = Omega.domain from rfl,
    Omega.domain, Semiformula.Operator.val, Semiformula.Operator.Mem.sentence_eq] at h
  obtain ⟨u,v,⟨hu,hv⟩,p,q,d⟩ := h
  let U' : W.N := ⟨u, (dom_iff _).mpr hu⟩
  let V' : W.N := ⟨v, (dom_iff _).mpr hv⟩
  exact e W a b c U' V' (hP W a b U' p) (hQ W a b V' q) (hR W U' V' c d)

theorem Produces.comp (base : 𝗭 ⊆ T) (p : Produces T x y r f) (q : Produces T x y s g)
    (d : Produces T r s z h) :
    Produces T x y z (fun W a b => h W (f W a b) (g W a b)) := by
  apply Cert.join base p q d
  rintro W a b c u v rfl rfl eq
  exact eq

theorem produces_left (base : 𝗭 ⊆ T) (x y : V) :
    Produces T x y x (fun _ a _ => a) := by
  refine ⟨same ⇜ ![#2,#0], ?_, ?_⟩
  · rw [Computes, ← tprovable_iff_provable, atThree, typed_sub]
    simp [Bootstrapping.Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail]
    exact C_trans (CK_of_C_of_C (C_trans and₂ and₂) and₁)
      (CK_of_CC (numAt_unique base x _ _))
  · intro W a b c h
    exact (Omega.Internal.eq_iff_val _ _).mpr (by simpa [same] using h)

theorem produces_right (base : 𝗭 ⊆ T) (x y : V) :
    Produces T x y y (fun _ _ b => b) := by
  refine ⟨same ⇜ ![#2,#1], ?_, ?_⟩
  · rw [Computes, ← tprovable_iff_provable, atThree, typed_sub]
    simp [Bootstrapping.Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail]
    exact C_trans (CK_of_C_of_C (C_trans and₂ and₂) (C_trans and₂ and₁))
      (CK_of_CC (numAt_unique base y _ _))
  · intro W a b c h
    exact (Omega.Internal.eq_iff_val _ _).mpr (by simpa [same] using h)

theorem produces_const (T : SetTheory) [T.Presentation 𝚺 1] (x y : V) (n : ℕ) :
    Produces T x y (n : V) (fun _ _ _ => n) := by
  refine ⟨Iteration.number n ⇜ ![#2], ?_, ?_⟩
  · have h : numberFormula (n : V) = ⌜Iteration.number n⌝ :=
      Bootstrapping.Semiformula.ext (numCode_quote n)
    rw [Computes, ← tprovable_iff_provable, atThree, typed_sub]
    simp [Bootstrapping.Semiformula.substs_substs, Matrix.vecHead, Matrix.vecTail, numAt, h]
    exact C_trans and₂ and₂
  · intro W a b c h
    rw [Omega.Internal.eq_iff_val, numeral_value]
    simpa [show (n : W.carrier) = ofNat n from rfl] using h

theorem produces_add (base : 𝗭 ⊆ T) (x y : V) :
    Produces T x y (x+y) (fun _ a b => a+b) := by
  refine ⟨_, computes_add base x y, ?_⟩
  intro W a b c h
  rw [Omega.Internal.eq_iff_val, Omega.Internal.val_add]
  simpa [operation, show translation.func .add = graph .add from rfl, graph,
    Semiformula.Operator.val] using h

theorem produces_mul (base : 𝗭 ⊆ T) (x y : V) :
    Produces T x y (x*y) (fun _ a b => a*b) := by
  refine ⟨_, computes_mul base x y, ?_⟩
  intro W a b c h
  rw [Omega.Internal.eq_iff_val, Omega.Internal.val_mul]
  simpa [operation, show translation.func .mul = graph .mul from rfl, graph,
    Semiformula.Operator.val] using h

end Cardinals.Triples.UniformOmega
end
