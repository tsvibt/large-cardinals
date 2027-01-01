module

public import Cardinals.Triples.SchemaBodies
public import Cardinals.Triples.Truth

/-!
# A Σ₁ presentation of ZFC with the iterated ineffability scheme

The recognition of schema instances is extensional on standard codes. The
splitting lemmas retain the actual internal formula and block number in any
model of IΣ₁, as needed for a proof interpretation.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.Reflection

def sepTest : Predicate := .mkSigma
  “p. ∃ t b, !(isSemiformula ℒₛₑₜ).sigma 1 t ∧ !sepGraph b t ∧ !(closureGraph ℒₛₑₜ) p b”

def replTest : Predicate := .mkSigma
  “p. ∃ t b, !(isSemiformula ℒₛₑₜ).sigma 2 t ∧ !replGraph b t ∧ !(closureGraph ℒₛₑₜ) p b”

def blockFormula := Locality.unbounded Iteration.good

def blockTest : Predicate := .mkSigma
  “p. ∃ i, !(applicationGraph blockFormula) p (i + 1)”

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem sepTest_iff (x : V) : Holds sepTest x ↔
    ∃ t, IsSemiformula ℒₛₑₜ 1 t ∧ IsClosure ℒₛₑₜ x (sepCode t) := by
  simp only [Holds, sepTest, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  simp

theorem replTest_iff (x : V) : Holds replTest x ↔
    ∃ t, IsSemiformula ℒₛₑₜ 2 t ∧ IsClosure ℒₛₑₜ x (replCode t) := by
  simp only [Holds, replTest, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  simp

theorem blockTest_iff (x : V) : Holds blockTest x ↔
    ∃ i : V, x = application blockFormula (i + 1) := by
  simp only [Holds, blockTest, Bounding.HierarchySymbol.Semiformula.val_mkSigma]
  simp

end

theorem block_sentence (i : ℕ) :
    applyNumber blockFormula (i+1) = Iteration.axiomAt i := by
  simp [applyNumber, Iteration.axiomAt, blockFormula]

theorem sep_mem (σ : SetTheorySentence) :
    Holds sepTest (⌜σ⌝ : ℕ) ↔ σ ∈ 𝗦𝗘𝗣 := by
  rw [sepTest_iff]
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨φ, rfl⟩ := IsSemiformula.sound ht
    rw [← sep_quote, closure_iff, Sentence.quote_inj_iff] at he
    exact he.symm ▸ IsSeparationAxiom.separation φ
  · rintro (⟨φ⟩ : IsSeparationAxiom σ)
    refine ⟨⌜φ⌝, Semiformula.quote_isSemiformul₁ φ, ?_⟩
    rw [← sep_quote, closure_iff]
    rfl

theorem repl_mem (σ : SetTheorySentence) :
    Holds replTest (⌜σ⌝ : ℕ) ↔ σ ∈ 𝗥𝗘𝗣𝗟 := by
  rw [replTest_iff]
  constructor
  · rintro ⟨t, ht, he⟩
    obtain ⟨φ, rfl⟩ := IsSemiformula.sound (n := 2) ht
    rw [← repl_quote, closure_iff, Sentence.quote_inj_iff] at he
    exact he.symm ▸ IsReplacementAxiom.replacement φ
  · rintro (⟨φ⟩ : IsReplacementAxiom σ)
    refine ⟨⌜φ⌝, by simpa using Semiformula.quote_isSemiformula (V := ℕ) φ, ?_⟩
    rw [← repl_quote, closure_iff]
    rfl

theorem block_mem (σ : SetTheorySentence) :
    Holds blockTest (⌜σ⌝ : ℕ) ↔ σ ∈ Set.range Iteration.axiomAt := by
  rw [blockTest_iff, Set.mem_range]
  apply exists_congr
  intro i
  have eq := application_quote (V := ℕ) blockFormula (i+1)
  rw [natCast_nat, block_sentence] at eq
  rw [eq, Sentence.quote_inj_iff, eq_comm]

abbrev present (T : SetTheory) (a : Predicate)
    (h : ∀ σ : SetTheorySentence, Holds a (⌜σ⌝ : ℕ) ↔ σ ∈ T) :
    T.Presentation 𝚺 1 where
  prenex := a.sigma_prop.prenex
  mem_iff σ := by
    simpa [Holds, Bounding.Hierarchy.models_prenex, -Bounding.Prenex.val_sigmaInv] using h σ

theorem present_iff {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    (T : SetTheory) (a : Predicate)
    (h : ∀ σ : SetTheorySentence, Holds a (⌜σ⌝ : ℕ) ↔ σ ∈ T) (x : V) :
    letI := present T a h
    x ∈ T.axiomClass ↔ Holds a x :=
  (models_iff_of_provable_iff (a.sigma_prop.provable_prenex 𝗜𝚺₁) V ![x]).symm

scoped instance separation : (𝗦𝗘𝗣).Presentation 𝚺 1 := present _ sepTest sep_mem
scoped instance replacement : (𝗥𝗘𝗣𝗟).Presentation 𝚺 1 := present _ replTest repl_mem
scoped instance extensions : Theory.Presentation (Set.range Iteration.axiomAt) 𝚺 1 :=
  present _ blockTest block_mem

private theorem eq_finite : Set.Finite (𝗘𝗤 ℒₛₑₜ) := by
  rw [Theory.Eq.defeq]
  apply Set.Finite.union
  · apply Set.Finite.union
    · exact Set.finite_insert.mpr (Set.finite_insert.mpr (Set.finite_singleton _))
    · apply Set.Finite.subset (Set.finite_empty : Set.Finite (∅ : SetTheory))
      rintro _ ⟨⟨k,f⟩,rfl⟩
      exact Empty.elim f
  · apply Set.Finite.subset (show Set.Finite ({Theory.Eq.relExt (L := ℒₛₑₜ) Language.Set.Rel.eq,
      Theory.Eq.relExt (L := ℒₛₑₜ) Language.Set.Rel.mem} : SetTheory) from
        Set.finite_insert.mpr (Set.finite_singleton _))
    rintro _ ⟨⟨k,r⟩,rfl⟩
    cases r
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem basic_finite : Set.Finite 𝗕𝗦𝗧 := by
  let extra : List SetTheorySentence := [
    “∃ e, !isEmpty e”,
    “∀ x y, x = y ↔ ∀ z, z ∈ x ↔ z ∈ y”,
    “∀ x y, ∃ z, ∀ w, w ∈ z ↔ w = x ∨ w = y”,
    “∀ x, ∃ y, ∀ z, z ∈ y ↔ ∃ w ∈ x, z ∈ w”,
    “∀ x, ∃ y, ∀ z, z ∈ y ↔ z ⊆ x”,
    “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧ (∀ x ∈ I, ∀ x', !isSucc x' x → x' ∈ I)”,
    “∀ x, !isNonempty x → ∃ y ∈ x, ∀ z ∈ x, z ∉ y”]
  apply (eq_finite.union (List.finite_toSet extra)).subset
  intro σ h
  cases h with
  | equality _ he => exact Or.inl he
  | _ =>
    right
    change _ ∈ extra
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]

scoped instance basic : (𝗕𝗦𝗧).Presentation 𝚺 1 :=
  Theory.Presentation.ofFinite 𝗕𝗦𝗧 basic_finite

scoped instance choice : (𝗔𝗖).Presentation 𝚺 1 := Theory.Presentation.singleton Axiom.choice

scoped instance zfc : (𝗭𝗙𝗖).Presentation 𝚺 1 :=
  Theory.Presentation.add (Theory.Presentation.add (Theory.Presentation.add basic separation)
    replacement) choice

scoped instance target : Iteration.theory.Presentation 𝚺 1 :=
  Theory.Presentation.add zfc extensions

section
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem base_iff (x : V) : x ∈ (𝗭𝗙𝗖).axiomClass ↔
    ((x ∈ (𝗕𝗦𝗧).axiomClass ∨ Holds sepTest x) ∨ Holds replTest x) ∨ x ∈ (𝗔𝗖).axiomClass := by
  exact (Theory.mem_axiomClass_union (T := 𝗭𝗙) (U := 𝗔𝗖)).trans
    (.or ((Theory.mem_axiomClass_union (T := 𝗭) (U := 𝗥𝗘𝗣𝗟)).trans
      (.or ((Theory.mem_axiomClass_union (T := 𝗕𝗦𝗧) (U := 𝗦𝗘𝗣)).trans
        (.or .rfl (present_iff _ _ sep_mem x))) (present_iff _ _ repl_mem x))) .rfl)

theorem target_iff (x : V) : x ∈ Iteration.theory.axiomClass ↔
    x ∈ (𝗭𝗙𝗖).axiomClass ∨ ∃ i : V, x = application blockFormula (i+1) :=
  (Theory.mem_axiomClass_union (T := 𝗭𝗙𝗖) (U := Set.range Iteration.axiomAt)).trans
    (.or .rfl ((present_iff _ _ block_mem x).trans (blockTest_iff x)))

end
end Cardinals.Triples.Reflection
end
