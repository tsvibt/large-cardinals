module

public import Cardinals.Triples.OrdinalRun

/-! Agreement of successful partial ordinal recursions, using only Zermelo theory. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.OrdinalRun

set_option maxHeartbeats 2000000

variable {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭]
variable {σ : SetTheorySemisentence 2} {f g x y a b : W}

/-- The fallback for an undefined history is only used to instantiate
Foundation's coherence theorem. No run may take a fallback step. -/
def Answer (σ : SetTheorySemisentence 2) (f x : W) :=
  (Seq f ∧ ∃ y, W ⊧/![f,y] σ) ∧ (W ⊧/![f,x] σ) ∨
    ¬(Seq f ∧ ∃ y, W ⊧/![f,y] σ) ∧ x = ∅

def answerDef (σ : SetTheorySemisentence 2) : SetTheorySemisentence 2 :=
  “f x. ((!seq.dfn f ∧ ∃ y, !σ f y) ∧ !σ f x) ∨
    (¬(!seq.dfn f ∧ ∃ y, !σ f y) ∧ !isEmpty x)”

instance answer_defined (σ : SetTheorySemisentence 2) :
    ℒₛₑₜ-relation[W] (Answer σ) via answerDef σ :=
  ⟨fun v => by simp [Answer,answerDef,← imp_iff_not_or]⟩

instance answer_definable (σ : SetTheorySemisentence 2) : ℒₛₑₜ-relation[W] (Answer σ) :=
  (answer_defined σ).to_definable

theorem answer_unique (hF : Functional W σ) (f : W) : ∃! x : W, Answer σ f x := by
  by_cases h : Seq f ∧ ∃ y, W ⊧/![f,y] σ
  · obtain ⟨x,hx⟩ := h.2
    refine ⟨x,.inl ⟨h,hx⟩,?_⟩
    rintro y (⟨_,hy⟩ | ⟨bad,_⟩)
    · exact hF f h.1 y x hy hx
    exact (bad h).elim
  refine ⟨∅,.inr ⟨h,rfl⟩,?_⟩
  rintro y (⟨bad,_⟩|⟨_,eq⟩)
  · exact (h bad).elim
  exact eq

def nextValue (hF : Functional W σ) (f : W) := Classical.choose! (answer_unique hF f)

theorem nextValue_definable (hF : Functional W σ) : ℒₛₑₜ-function₁ (nextValue hF) := by
  suffices ℒₛₑₜ-relation[W] (· = nextValue hF ·) from this
  simp only [nextValue, Classical.choose!_eq_iff_right]
  definability

theorem nextValue_eq (hF : Functional W σ) (s : Seq f) (v : W ⊧/![f,x] σ) :
    x = nextValue hF f :=
  (Classical.choose!_eq_iff_right (answer_unique hF f)).mpr (.inl ⟨⟨s,x,v⟩,v⟩)

namespace Run

theorem attempt (hF : Functional W σ) (hf : Run σ f) : IsAttempt (nextValue hF) f := by
  refine ⟨hf.1,fun b hb y => ?_⟩
  rw [← nextValue_eq hF (seq_before hf.1 hb) (hf.2 b hb)]
  constructor
  · exact fun m => (value_of_mem hf.1 m).symm
  rintro rfl
  exact value_mem hf.1 hb

theorem coherent (hF : Functional W σ) (hf : Run σ f) (hg : Run σ g)
    (o : IsOrdinal b) (sf : b ⊆ lh f) (sg : b ⊆ lh g) : f ↾ b = g ↾ b :=
  IsAttempt.isAttempt_coherent (α := ⟨_,isOrdinal_lh f⟩) (β := ⟨_,isOrdinal_lh g⟩)
    (hf.attempt hF) (hg.attempt hF) rfl rfl ⟨b,o⟩ ⟨sf,sg⟩

theorem agree (hF : Functional W σ) (hf : Run σ f) (hg : Run σ g)
    (hb : b ∈ lh f) (hc : b ∈ lh g) : f ‘ b = g ‘ b :=
  IsAttempt.eq_of_isAttempt (γ := ⟨b,Seq.isOrdinal_of_mem_lh hb⟩)
    (hf.attempt hF) (hg.attempt hF) (value_mem hf.1 hb) (value_mem hg.1 hc)

theorem initial (hF : Functional W σ) (hf : Run σ f) (hg : Run σ g)
    (sub : lh f ⊆ lh g) : g ↾ (lh f) = f :=
  IsAttempt.isAttempt_restrict_eq_of_le (α := ⟨_,isOrdinal_lh g⟩) (β := ⟨_,isOrdinal_lh f⟩)
    sub (hg.attempt hF) (hf.attempt hF) rfl rfl

theorem unique (hF : Functional W σ) (hf : Run σ f) (hg : Run σ g)
    (eq : lh f = lh g) : f = g :=
  IsAttempt.isAttempt_unique (α := ⟨_,isOrdinal_lh g⟩)
    (hf.attempt hF) (hg.attempt hF) eq rfl

end Run

end Cardinals.Triples.OrdinalRun
end
