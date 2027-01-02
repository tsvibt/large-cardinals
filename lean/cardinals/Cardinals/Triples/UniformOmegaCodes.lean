module

public import Cardinals.Triples.UniformOmegaTrace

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

open scoped Cardinals.Triples.Internal

variable {x y r s : V} {f g : Op}

theorem Produces.add (base : 𝗭 ⊆ T) (p : Produces T x y r f) (q : Produces T x y s g) :
    Produces T x y (r+s) (fun W a b => f W a b + g W a b) :=
  Produces.comp base p q (produces_add base r s)

theorem Produces.mul (base : 𝗭 ⊆ T) (p : Produces T x y r f) (q : Produces T x y s g) :
    Produces T x y (r*s) (fun W a b => f W a b * g W a b) :=
  Produces.comp base p q (produces_mul base r s)

theorem Produces.succ (base : 𝗭 ⊆ T) (p : Produces T x y r f) :
    Produces T x y (r+1) (fun W a b => f W a b + 1) := by
  simpa using Produces.add base p (produces_const T x y 1)

theorem any_cert (T : SetTheory) [T.Presentation 𝚺 1] (x y z : V) :
    Cert T x y z (fun _ _ _ _ => True) := by
  refine ⟨⊤, ?_, fun _ _ _ _ _ => trivial⟩
  rw [Computes, ← tprovable_iff_provable, atThree]
  change _ ⊢ _ 🡒 (⊤ : Frm 3).subst _
  rw [Bootstrapping.Semiformula.substs_verum]
  exact C_of_conseq verum

theorem lt_cert (base : 𝗭 ⊆ T) (h : x < y) :
    Cert T x y y (fun _ a b _ => a < b) := by
  obtain ⟨d, hd⟩ := exists_add_of_le (lt_iff_succ_le.mp h)
  have he : Cert T x y y (fun _ a _ c => a < c) := by
    have e := produces_add base (x+1) d
    rw [← hd] at e
    refine Cert.join base (Produces.succ base (produces_left base x y)) (any_cert T x y d)
      e ?_
    rintro W a b c u v rfl _ rfl
    rw [lt_iff_succ_le]
    simp
  exact (he.both (produces_right base x y)).weaken (by
    rintro W a b c ⟨h, rfl⟩
    exact h)

theorem le_cert (base : 𝗭 ⊆ T) (h : y ≤ x) :
    Cert T x y x (fun _ a b _ => b ≤ a) := by
  obtain ⟨d, hd⟩ := exists_add_of_le h
  have he : Cert T x y x (fun _ _ b c => b ≤ c) := by
    have e := produces_add base y d
    rw [← hd] at e
    refine Cert.join base (produces_right base x y) (any_cert T x y d) e ?_
    rintro W a b c u v rfl _ rfl
    simp
  exact (he.both (produces_left base x y)).weaken (by
    rintro W a b c ⟨h, rfl⟩
    exact h)

theorem produces_pair (base : 𝗭 ⊆ T) (x y : V) :
    Produces T x y ⟪x,y⟫ (fun _ a b => ⟪a,b⟫) := by
  have p := produces_left base x y
  have q := produces_right base x y
  by_cases h : x < y
  · rw [pair, ite_eq_left h]
    refine Cert.join base (Produces.add base (Produces.mul base q q) p)
      (lt_cert base h) (produces_left base _ _) ?_
    intro W a b c u v hu hv hc
    change a < b at hv
    change c = ⟪a,b⟫
    exact hc.trans (hu.trans (by rw [pair, ite_eq_left hv]))
  · rw [pair, ite_eq_right h]
    refine Cert.join base (Produces.add base (Produces.add base (Produces.mul base p p) p) q)
      (le_cert base (le_of_not_gt h)) (produces_left base _ _) ?_
    intro W a b c u v hu hv hc
    change b ≤ a at hv
    change c = ⟪a,b⟫
    exact hc.trans (hu.trans (by rw [pair, ite_eq_right (not_lt.mpr hv)]))

theorem Produces.paired (base : 𝗭 ⊆ T) (p : Produces T x y r f) (q : Produces T x y s g) :
    Produces T x y ⟪r,s⟫ (fun W a b => ⟪f W a b,g W a b⟫) :=
  Produces.comp base p q (produces_pair base r s)

theorem produces_node (base : 𝗭 ⊆ T) (x y : V) (tag sym : ℕ) :
    Produces T x y (⟪↑tag,2,↑sym,?[x,y]⟫ + 1)
      (fun _ a b => ⟪↑tag,2,↑sym,?[a,b]⟫ + 1) := by
  have hz : Produces T x y 0 (fun _ _ _ => 0) := by simpa using produces_const T x y 0
  have ht : Produces T x y 2 (fun _ _ _ => 2) := by simpa using produces_const T x y 2
  have q := Produces.succ base (Produces.paired base (produces_right base x y) hz)
  have p := Produces.succ base (Produces.paired base (produces_left base x y) q)
  exact Produces.succ base (Produces.paired base (produces_const T x y tag)
    (Produces.paired base ht (Produces.paired base (produces_const T x y sym) p)))

theorem produces_func (base : 𝗭 ⊆ T) (x y : V) (sym : ℕ) :
    Produces T x y (qqFunc 2 (sym : V) ?[x,y])
      (fun _ a b => qqFunc 2 (sym : _) ?[a,b]) := by
  simpa only [qqFunc, Nat.cast_ofNat] using produces_node base x y 2 sym

theorem produces_rel (base : 𝗭 ⊆ T) (x y : V) (sym : ℕ) :
    Produces T x y (qqRel 2 (sym : V) ?[x,y])
      (fun _ a b => qqRel 2 (sym : _) ?[a,b]) := by
  simpa only [qqRel, Nat.cast_zero] using produces_node base x y 0 sym

theorem produces_nrel (base : 𝗭 ⊆ T) (x y : V) (sym : ℕ) :
    Produces T x y (qqNRel 2 (sym : V) ?[x,y])
      (fun _ a b => qqNRel 2 (sym : _) ?[a,b]) := by
  simpa only [qqNRel, Nat.cast_one] using produces_node base x y 1 sym

theorem produces_ex (base : 𝗭 ⊆ T) (x y : V) :
    Produces T x y (qqExs x) (fun _ a _ => qqExs a) := by
  simpa only [qqExs, Nat.cast_ofNat] using
    Produces.succ base (Produces.paired base (produces_const T x y 7) (produces_left base x y))

end Cardinals.Triples.UniformOmega
end
