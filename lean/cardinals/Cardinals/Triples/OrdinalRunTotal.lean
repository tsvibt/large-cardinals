module

public import Cardinals.Triples.OrdinalRunCoherence

/-! Every ordinal has a unique run of a total functional step in ZF. -/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.OrdinalRun

set_option maxHeartbeats 2000000

variable {W : Type*} [SetStructure W] [Nonempty W]
variable {σ : SetTheorySemisentence 2} {f g x y a b : W}

section Z
variable [W↓[ℒₛₑₜ] ⊧* 𝗭]

theorem of_attempt (hF : Functional W σ) (hT : Total W σ)
    (hf : IsAttempt (nextValue hF) f) : Run σ f := by
  refine ⟨hf.1,fun b hb => ?_⟩
  have s := seq_before hf.1 hb
  obtain ⟨x,hx⟩ := hT _ s
  have v := (hf.2 b hb _).mp (value_mem hf.1 hb)
  rw [v,← nextValue_eq hF s hx]
  exact hx

/-- A graph of individual values makes sense even if the ambient structure
does not admit the whole recursion. -/
def At (σ : SetTheorySemisentence 2) (b x : W) : Prop :=
  ∃ f : W, Run σ f ∧ b ∈ lh f ∧ f ‘ b = x

def atDef (σ : SetTheorySemisentence 2) : SetTheorySemisentence 2 :=
  let R := runDef σ
  f“b x. ∃ f, !R f ∧ b ∈ !lh.dfn f ∧ !value.dfn f b = x”

@[simp] theorem at_iff (σ : SetTheorySemisentence 2) (b x : W) :
    (W ⊧/![b,x] (atDef σ)) ↔ At σ b x := by
  simp [At,atDef,runDef,Run]

instance at_defined (σ : SetTheorySemisentence 2) :
    ℒₛₑₜ-relation[W] (At σ) via atDef σ :=
  ⟨fun v => by simp [At,atDef,runDef,Run]⟩

instance at_definable (σ : SetTheorySemisentence 2) : ℒₛₑₜ-relation[W] (At σ) :=
  (at_defined σ).to_definable

theorem At.unique (hF : Functional W σ) (hx : At σ b x) (hy : At σ b y) : x = y := by
  obtain ⟨f,hf,hb,rfl⟩ := hx
  obtain ⟨g,hg,hc,rfl⟩ := hy
  exact Run.agree hF hf hg hb hc

theorem at_iff_step :
    At σ b x ↔ ∃ f : W, Run σ f ∧ lh f = b ∧ (W ⊧/![f,x] σ) := by
  constructor
  · rintro ⟨f,hf,hb,rfl⟩
    exact ⟨_,hf.before hb,lh_before hf.1 hb,hf.2 _ hb⟩
  rintro ⟨f,hf,rfl,hx⟩
  have h := hf.extend hx
  exact ⟨_,h,by rw [Seq.lh_seqCons x hf.1]; simp,value_of_mem h.1 (lh_mem_seqCons f x)⟩

end Z

variable [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem exists_run (hF : Functional W σ) (hT : Total W σ) (o : IsOrdinal a) :
    ∃ f, Run σ f ∧ lh f = a := by
  obtain ⟨f,hf,len⟩ := Replacement.attempt_function_exists
    (nextValue hF) (nextValue_definable hF) ⟨a,o⟩
  exact ⟨f,of_attempt hF hT hf,len⟩

theorem unique_run (hF : Functional W σ) (hT : Total W σ) (o : IsOrdinal a) :
    ∃! f, Run σ f ∧ lh f = a := by
  obtain ⟨f,hf,ha⟩ := exists_run hF hT o
  exact ⟨f,⟨hf,ha⟩,fun _ h => Run.unique hF h.1 hf (h.2.trans ha.symm)⟩

theorem unique_value (hF : Functional W σ) (hT : Total W σ) (o : IsOrdinal b) :
    ∃! x, At σ b x := by
  obtain ⟨f,hf,len⟩ := exists_run hF hT o
  obtain ⟨x,hx⟩ := hT f hf.1
  have hit : At σ b x := at_iff_step.mpr ⟨f,hf,len,hx⟩
  exact ⟨x,hit,fun _ h => At.unique hF h hit⟩

end Cardinals.Triples.OrdinalRun
end
