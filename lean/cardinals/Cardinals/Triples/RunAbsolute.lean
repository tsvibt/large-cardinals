module

public import Cardinals.Triples.RunAbsoluteFunctions

/-! Transport full ordinal runs along the ambient inclusion. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.AmbientPair

set_option maxHeartbeats 2500000

variable {U W : Type} {Q : Type} [SetStructure U] [SetStructure W] [SetStructure Q]
  [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty Q] [Q↓[ℒₛₑₜ] ⊧* 𝗭]
  {j : U → W} {i : W → Q} {w : W} {D : Q} (p : AmbientPair j i w D)
include p

open OrdinalRun

variable {σ τ : SetTheorySemisentence 2} {f : W}

/-- It suffices to transport the step relation on initial segments
of this particular run. Both the history and output are mapped. -/
theorem transfer_run_at (r : Run σ f)
    (forward : ∀ b ∈ lh f, (W ⊧/![f ↾ b,f ‘ b] σ) → (Q ⊧/![i (f ↾ b),i (f ‘ b)] τ)) :
    Run τ (i f) := by
  refine ⟨(p.seq_iff f).mpr r.1,?_⟩
  intro t ht
  rw [← p.lh_eq] at ht
  obtain ⟨b,hb,rfl⟩ := p.initial _ ht
  rw [← p.restrict_eq,← p.value_eq]
  exact forward b hb (r.2 b hb)

theorem transfer_run_seq
    (forward : ∀ h x : W, Seq h → (W ⊧/![h,x] σ) → (Q ⊧/![i h,i x] τ))
    (r : Run σ f) : Run τ (i f) :=
  p.transfer_run_at r fun _ hb => forward _ _ (seq_before r.1 hb)

theorem transfer_run
    (forward : ∀ h x : W, (W ⊧/![h,x] σ) → (Q ⊧/![i h,i x] τ))
    (r : Run σ f) : Run τ (i f) :=
  p.transfer_run_seq (fun h x _ => forward h x) r

/-- An internal attempt witnessing a value at a specified ordinal
yields an attempt of the same mapped length in the ambient model. -/
theorem transfer_length {a : W}
    (forward : ∀ h x : W, Seq h → (W ⊧/![h,x] σ) → (Q ⊧/![i h,i x] τ))
    (exists_run : ∃ f, Run σ f ∧ lh f = a) : ∃ g, Run τ g ∧ lh g = i a := by
  obtain ⟨f,hf,len⟩ := exists_run
  exact ⟨i f,p.transfer_run_seq forward hf,by rw [← p.lh_eq,len]⟩

theorem transfer_attempt {F : W → W} {G : Q → Q}
    (preserve : ∀ h : W, Seq h → i (F h) = G (i h))
    (r : IsAttempt F f) : IsAttempt G (i f) := by
  refine ⟨(p.seq_iff f).mpr r.1,?_⟩
  intro t ht y
  rw [← p.lh_eq] at ht
  obtain ⟨b,hb,rfl⟩ := p.initial _ ht
  rw [← p.restrict_eq,← preserve _ (seq_before r.1 hb)]
  constructor
  · intro hit
    obtain ⟨v,rfl⟩ := (p.components hit).2
    exact congrArg i ((r.2 b hb v).mp ((p.pair_mem _ _ _).mp hit))
  rintro rfl
  exact (p.pair_mem _ _ _).mpr ((r.2 b hb _).mpr rfl)

end Cardinals.Triples.AmbientPair
end
