module

public import Cardinals.Triples.StageSupport

/-! Reflection with two ordinal parameters, then two nested inductions
inside the ambient Zermelo structure. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.StageSupport
open Iteration TwinRegions
set_option maxHeartbeats 3000000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
  {κ μ n a C A D : V} (L : Twins.ClassOrder V)

/-- Pair the parameters for selection, unpack them for indiscernibility.
The pair itself need not be an ordinal. -/
theorem reflect_two (h : Twins κ μ) (hm : κ ∈ μ) (hn : n ∈ κ) (ha : a ∈ κ)
    (χ : SetTheorySemisentence 3) (hx : V ⊧/![κ,n,a] χ)
    (c : L.Certified C) (club : Club κ C) :
    ∃ i ∈ C, V ⊧/![i,n,a] χ := by
  by_contra bad
  let ψ : SetTheorySemisentence 3 :=
    f“k p D. !Club.dfn k D ∧ ∀ l b, p = !kpair.dfn l b → ∀ i ∈ D, ¬ !χ i l b”
  have test (k D : V) : (V ⊧/![k,⟨n,a⟩ₖ,D] ψ) ↔ Club k D ∧ ∀ i ∈ D, ¬(V ⊧/![i,n,a] χ) := by
    simp [ψ,kpair_iff]
  obtain ⟨B,_,hd,φ,defn⟩ := L.select (κ := κ) (p := ⟨n,a⟩ₖ) ψ
    ⟨C,c,(test κ C).mpr ⟨club,fun i hi hiχ => bad ⟨i,hi,hiχ⟩⟩⟩
  have step := h.two f“k n a. ∃ z, !φ k (!kpair.dfn n a) z ∧ !ψ k (!kpair.dfn n a) z” hn ha
  simp at step
  obtain ⟨E,he,yes⟩ := step.mp ⟨B,(defn B).mpr rfl,hd⟩
  obtain ⟨ce,no⟩ := (test μ E).mp yes
  have cof : Cofinal κ E := by
    intro i hi
    obtain ⟨j,hj,ij,jd⟩ := (test κ B).mp hd |>.1.2.1 i hi
    have point := h.three f“k n a j. ∀ z, !φ k (!kpair.dfn n a) z → j ∈ z” hn ha hj
    simp at point
    exact ⟨j,hj,ij,point.mp (fun u hu => (defn u).mp hu ▸ jd) E he⟩
  exact no κ (ce.2.2 κ hm ⟨a,ha⟩ cof) hx

abbrev Certified := Tower (V := V) L.throughDef L.cert

variable (h : TwinRegions A D)
include h

theorem at_height (hn : n ∈ height A) : Certified L n (height A) (height A) := by
  have ok := h.ordinal
  let k := height A
  apply ordinal_induction (fun l => l ∈ k → Certified L l k k)
    (by unfold Certified; definability) _ n (IsOrdinal.of_mem hn) hn
  intro l ol prev hl
  apply ordinal_induction (fun d => d ∈ succ k → Certified L l k d)
    (by unfold Certified; definability) _ k ok (mem_succ_self _)
  intro d od ih hd
  apply assemble _ _ hd ((L.through_iff _ _).mpr (h.through_height L))
    (fun m hm => prev m hm (ok.transitive _ hl _ hm))
  intro b hb C c club
  have bk : b ∈ k := (IsOrdinal.subset_iff.mpr (mem_succ_iff.mp hd)) b hb
  let χ : SetTheorySemisentence 3 := “y l b. b ∈ y ∧ !(towerDef L.throughDef L.cert) l y b”
  have read (y : V) : (V ⊧/![y,l,b] χ) ↔ b ∈ y ∧ Certified L l y b := by simp [χ,Certified]
  obtain ⟨y,hy,t⟩ := reflect_two L h.indiscernible h.lt hl bk χ
    ((read k).mpr ⟨bk,ih b hb (mem_succ_iff.mpr (.inr bk))⟩) c club
  exact ⟨y,hy,(read y).mp t⟩

theorem unbounded (hn : n ∈ height A) (ha : a ∈ height A) :
    ∃ y ∈ height A, a ∈ y ∧ Certified L n y y := by
  have step := h.indiscernible.two
    “k n a. ∃ i ∈ k, a ∈ i ∧ !(towerDef L.throughDef L.cert) n i i” hn ha
  simp [-mem_height] at step
  exact step.mpr ⟨_,h.lt,ha,at_height L h hn⟩

theorem meets (hn : n ∈ height A) (ha : a ∈ height A)
    (c : L.Certified C) (club : Club (height A) C) :
    ∃ y ∈ C, a ∈ y ∧ Certified L n y y := by
  let χ : SetTheorySemisentence 3 := “y n a. a ∈ y ∧ !(towerDef L.throughDef L.cert) n y y”
  have read (y : V) : (V ⊧/![y,n,a] χ) ↔ a ∈ y ∧ Certified L n y y := by simp [χ,Certified]
  obtain ⟨y,hy,t⟩ := reflect_two L h.indiscernible h.lt hn ha χ
    ((read _).mpr ⟨ha,at_height L h hn⟩) c club
  exact ⟨y,hy,(read y).mp t⟩

end Cardinals.Triples.StageSupport
end
