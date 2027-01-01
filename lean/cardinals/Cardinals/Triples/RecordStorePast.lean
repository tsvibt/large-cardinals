module

public import Cardinals.Triples.RecordStorePrepare

/-!
# Storing two past columns

The code ⟪r,O,V⟫ names the request data and two consecutive columns.
We check the edges from the base through O and V to the current column,
all at the full height of the trial. This is just the past-column part
of a record. Qualification and the two signed readings are separate.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.RecordStore
open Language GroundCode
open Code.Internal

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
  {w v t z j O V H L g e s B U y A n h l r : M}

def Full (w O V : M) := edge (core w) (π₁ (core w)) O V

theorem full_def : ℒₒᵣ-relation₃[M] Full := by
  have := core_def (M := M)
  unfold Full
  apply DefinableRel₄.comp (P := edge)
  · apply DefinableFunction₁.comp (F := core); infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := core); infer_instance
  · infer_instance
  infer_instance

theorem full_pack (d : Code.Valid false g e s) :
    Full (Guard.pack H L g e s B U y A) O V ↔ Edge d H O V := by
  let b := core (Guard.pack H L g e s B U y A)
  have d' : Code.Valid false (graph b) (unit b) (carrier b) := by
    simpa only [b,core,Guard.pack,setTail,GroundCode.graph,GroundCode.unit,carrier,tail,pi₁_pair,pi₂_pair] using d
  change edge b (π₁ b) O V ↔ _
  rw [edge_iff d']
  simp only [b,core,Guard.pack,setTail,GroundCode.graph,GroundCode.unit,carrier,tail,pi₁_pair,pi₂_pair]

def Past (w r j : M) :=
  ∃ O V, recValue w j = ⟪r,O,V⟫ ∧ Full w (base (core w)) O ∧
    Full w O V ∧ Full w V (current (core w))

theorem past_def : ℒₒᵣ-relation₃[M] Past := by
  have := core_def (M := M)
  have := full_def (M := M)
  have := recValue_def (M := M)
  unfold Past
  definability

theorem past_pack (d : Code.Valid false g e s) :
    Past (Guard.pack H L g e s B U y A) r j ↔
      ∃ O V, recValue (Guard.pack H L g e s B U y A) j = ⟪r,O,V⟫ ∧
        Edge d H B O ∧ Edge d H O V ∧ Edge d H V U := by
  simp only [Past,full_pack d]
  simp only [base,current,core,Guard.pack,setTail,tail,pi₁_pair,pi₂_pair]

theorem Past.numerical (p : Past w r j) (eq : core w = core v) : Past v r j := by
  unfold Past Full
  rw [recValue_numerical eq,← eq]
  exact p

theorem Past.change (p : Past w r j) (ch : Change w v) (eq : recValue v j = recValue w j) :
    Past v r j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,d,rfl,rfl⟩ := ch
  rw [past_pack d,eq]
  exact (past_pack d).mp p

theorem Past.move (p : Past w r j) (step : Guard.Advance w v) : Past v r j := by
  have eq := recValue_advance step j
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,d,next,_⟩ := step
  obtain ⟨O,V,er,b,f,gap⟩ := (past_pack d).mp p
  exact (past_pack d).mpr ⟨O,V,eq.trans er,b,f,gap.trans next⟩

/-- A trial with an available current column supplies the first edge
from the base. The next two advances supply both remaining edges. -/
theorem past_of_write (hr : Ground.Room n h l w) (pr : Guard.paired (core w))
    (first : Guard.Advance w v) (second : Guard.Advance v t)
    (wr : Write t z j ⟪r,current (core w),current (core v)⟫) : Past z r j := by
  have half : Full v (base (core v)) (current (core w)) ∧
      Full v (current (core w)) (current (core v)) := by
    have start : Full w (base (core w)) (current (core w)) :=
      (Guard.paired_zero hr pr).1.2.1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,d,next,_⟩ := first
    rw [full_pack d] at start
    rw [full_pack d,full_pack d]
    simp only [core,Guard.pack,setTail,base,current,tail,pi₁_pair,pi₂_pair] at start ⊢
    exact ⟨start,next⟩
  have all : Full t (base (core t)) (current (core w)) ∧
      Full t (current (core w)) (current (core v)) ∧
      Full t (current (core v)) (current (core t)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,d,next,_⟩ := second
    rw [full_pack d,full_pack d] at half
    rw [full_pack d,full_pack d,full_pack d]
    simp only [core,Guard.pack,setTail,base,current,tail,pi₁_pair,pi₂_pair] at half ⊢
    exact ⟨half.1,half.2,next⟩
  obtain ⟨ch,_,eq⟩ := wr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,d,rfl,rfl⟩ := ch
  rw [full_pack d,full_pack d,full_pack d] at all
  rw [past_pack d]
  refine ⟨_,_,eq,?_⟩
  simpa only [core,Guard.pack,setTail,base,current,tail,pi₁_pair,pi₂_pair] using all

/-- Residual instruction ⟪tag,r,j⟫ checks the past in slot j. -/
def test (w p : M) := Past w (π₁ (π₂ p)) (π₂ (π₂ p))

theorem test_def : ℒₒᵣ-relation[M] test := by
  have := past_def (M := M)
  unfold test
  definability

theorem test_local : Store.Local (M := M) test :=
  fun _ _ _ eq _ p => Past.numerical p eq

theorem test_records : Local (M := M) test :=
  fun _ _ _ ch old p => Past.change p ch (old _ ((pi₂_le_self _).trans (pi₂_le_self _)))

theorem test_move (step : Guard.Advance w v) (p : M) : test w p → test v p :=
  fun hp => Past.move hp step

end Cardinals.Triples.Selection.Bounded.Store.RecordStore
end
