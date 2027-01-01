module

public import Cardinals.Triples.CutTruthBook

/-!
# A single fair schedule of decisions and witness requests
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.CutTruth
open Language IsMapping Code Code.Internal Bounded.Store.GroundCode

set_option maxHeartbeats 3500000

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w a b x y i j k n r h l z p q e u v S T U W X Y Z : M}

def room (h l v : M) := Space h l (π₁ v) (π₁ (π₂ v))

theorem room_def : ℒₒᵣ-relation₃[M] room := by
  have := space_def (M := M)
  unfold room
  apply DefinableRel₄.comp (P := Space)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

@[simp] theorem room_at (w S a h l : M) : room h l ⟪w,S,a⟫ ↔ Space h l w S := by
  simp only [room,pi₁_pair,pi₂_pair]

def den (g z : M) := ⟪g,z,0⟫

/-- The name must be above the requested bound. Its value can vary from
trial to trial. Request zero chooses between two specified tokens. -/
def done (g r _s u : M) :=
  (π₁ r = 0 → π₁ (π₂ r) ∈ u ∨ π₂ (π₂ r) ∈ u) ∧
  (π₁ r ≠ 0 → ∃ z, π₁ (π₂ r) < z ∧ den g z ∈ u ∧ ⟪π₁ (π₂ (π₂ r)),z,π₂ (π₂ (π₂ r))⟫ ∈ u)

theorem done_def (g : M) : ℒₒᵣ-relation₃ (done g) := by
  unfold done den
  apply Definable.and
  · apply Definable.imp
    · definability
    apply Definable.or
    · apply DefinableRel.comp (P := (· ∈ ·))
      · apply DefinableFunction₁.comp (F := pi₁)
        apply DefinableFunction₁.comp (F := pi₂); infer_instance
      infer_instance
    apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply Definable.imp
  · apply Definable.not; definability
  apply Definable.exs
  apply Definable.and
  · definability
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance
  apply DefinableRel.comp (P := (· ∈ ·))
  · apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

namespace Book
variable (B : Book M) (g : M)

def holds (v p : M) := readRow B.row (π₁ v) (π₁ (π₂ v)) (π₂ (π₂ v)) p

theorem holds_def : ℒₒᵣ-relation B.holds := by
  have := B.ar
  unfold holds
  apply DefinableRel₄.comp (P := readRow B.row)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

def schedule : Plan M where
  room := room
  sat := B.holds
  roomDef := room_def
  satDef := B.holds_def
  shrink hi jl ok := less_space hi jl ok
  solved := done g
  solvedDef := done_def g

abbrev Chosen (s : M) := (B.schedule g).selected s

@[simp] theorem holds_at (w S a p : M) :
    B.holds ⟪w,S,a⟫ p ↔ readRow B.row w S a p := by
  simp only [holds,pi₁_pair,pi₂_pair]

theorem read {P : Test M} {d : ℕ} (row : B.row i = ⟨P,d⟩) :
    B.holds ⟪w,S,a⟫ ⟪i,e⟫ ↔ P.eval w S (values d a e) := by
  simp only [holds_at,readRow,pi₁_pair,pi₂_pair,row]

theorem declares_iff (guard : B.row g = ⟨Test.declares,1⟩) :
    B.holds ⟪w,S,a⟫ (den g z) ↔ here w S (zget a z) := by
  rw [den,B.read guard]
  simp [Test.declares,values]

def start (g : M) : M := insert (den g 0) ∅

theorem initial_open (guard : B.row g = ⟨Test.declares,1⟩) (model : M↓[ℒₒᵣ] ⊧ F) :
    (B.schedule g).Open (start g) := by
  intro h l
  obtain ⟨w,S,cap,seen⟩ := seed model h l 0
  obtain ⟨a,ha⟩ := constant_array (0 : M) 1
  refine ⟨⟪w,S,a⟫,(room_at _ _ _ _ _).mpr cap,?_⟩
  intro p hp
  have : p = den g 0 := by simpa [start] using hp
  subst p
  apply (B.declares_iff g guard).mpr
  rwa [ha 0 _root_.zero_lt_one]

theorem decide (hs : (B.schedule g).Open x)
    (alt : ∀ u, (B.schedule g).Open u →
      (B.schedule g).Open (insert p u) ∨ (B.schedule g).Open (insert q u)) :
    B.Chosen g x p ∨ B.Chosen g x q := by
  let J := B.schedule g
  have ready : ∀ v ∈ (∅ : M), J.selected x v := by simp
  have dense : ∀ u, J.Open u → Extends ∅ u → ∃ v, J.option ⟪0,p,q⟫ u v := by
    intro u op _
    rcases alt u op with left | right
    · refine ⟨_,fun _ h => mem_bitInsert_iff.mpr (.inr h),left,?_⟩
      change done g ⟪0,p,q⟫ u (insert p u)
      simp [done]
    refine ⟨_,fun _ h => mem_bitInsert_iff.mpr (.inr h),right,?_⟩
    change done g ⟪0,p,q⟫ u (insert q u)
    simp [done]
  obtain ⟨i,sol⟩ := J.fair hs ready dense
  have take := sol.1 (by simp)
  simp only [pi₂_pair,pi₁_pair] at take
  exact take.imp (fun h => ⟨i+1,h⟩) (fun h => ⟨i+1,h⟩)

end Book

end Cardinals.Triples.Selection.CutTruth
end
