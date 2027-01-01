module

public import Cardinals.Triples.BoundedPresent
public import Cardinals.Triples.SignCompression
public import Cardinals.Triples.InternalSeeds

/-!
# Numerical names on an unbounded supply of F trials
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

abbrev Good (w : M) := Valid false (Bounded.Store.GroundCode.graph w) (Bounded.Store.GroundCode.unit w) (carrier w)
abbrev root (t : Good w) := point t (base w) (π₁ w)
abbrev Active (t : Good w) (S : M) := Available t (π₁ w) (π₁ w) (base w) S

/-- The three fields are the original table and base, the current
column, and a single array of numerical values indexed by names. -/
def Space (h l w S : M) :=
  h ≤ π₁ w ∧ Good w ∧ edge w (π₁ w) (base w) S ∧ ∃ W, chain w (π₁ w) l S W

theorem space_def : ℒₒᵣ-relation₄[M] Space := by
  have vd : ℒₒᵣ-relation₃[M] (Valid false) :=
    FFL.FirstOrder.Defined.to_definable ⟨(valid_defined false).df⟩
  unfold Space Good
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Valid false)
    · apply DefinableFunction₁.comp (F := Bounded.Store.GroundCode.graph); infer_instance
    · apply DefinableFunction₁.comp (F := Bounded.Store.GroundCode.unit); infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := edge)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · apply DefinableFunction₁.comp (F := base); infer_instance
    infer_instance
  apply Definable.exs
  apply DefinableRel₅.comp (P := chain)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  all_goals infer_instance

theorem space_iff :
    Space h l w S ↔ h ≤ π₁ w ∧ ∃ t : Good w, Active t S ∧ ∃ W, Chain t (π₁ w) l S W := by
  constructor
  · rintro ⟨hi,t,step,W,rest⟩
    have link := (edge_iff t _ _ _).mp step
    exact ⟨hi,t,⟨le_rfl,link.gap,link⟩,W,(chain_iff t _ _ _ _).mp rest⟩
  rintro ⟨hi,t,live,W,rest⟩
  exact ⟨hi,t,(edge_iff t _ _ _).mpr live.edge,W,(chain_iff t _ _ _ _).mpr rest⟩

theorem less_space (hi : i ≤ h) (jl : j ≤ l) (room : Space h l w S) : Space i j w S := by
  obtain ⟨high,t,av,_,c⟩ := space_iff.mp room
  obtain ⟨_,front,_⟩ := c.split_at jl
  exact space_iff.mpr ⟨hi.trans high,t,av,_,front⟩

def here (w S x : M) :=
  ∃ U, chain w (level w) x (base w) U ∧
    ¬cmp false (Bounded.Store.GroundCode.graph w) (Bounded.Store.GroundCode.unit w) (entry w S 0) (entry w U (level w))

theorem here_def : ℒₒᵣ-relation₃[M] here := by
  unfold here
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₅.comp (P := chain)
    · infer_instance
    · apply DefinableFunction₁.comp (F := level); infer_instance
    · infer_instance
    · apply DefinableFunction₁.comp (F := base); infer_instance
    infer_instance
  apply Definable.not
  apply DefinableRel₄.comp (P := cmp false)
  · apply DefinableFunction₁.comp (F := Bounded.Store.GroundCode.graph); infer_instance
  · apply DefinableFunction₁.comp (F := Bounded.Store.GroundCode.unit); infer_instance
  · apply DefinableFunction₃.comp (F := entry) <;> infer_instance
  apply DefinableFunction₃.comp (F := entry)
  · infer_instance
  · infer_instance
  apply DefinableFunction₁.comp (F := level); infer_instance

theorem here_iff (t : Good w) :
    here w S x ↔ Present t (π₁ w) (base w) (coord t S 0) x := by
  simp only [here,chain_iff t,entry_eq t]
  rfl

theorem seed (model : M↓[ℒₒᵣ] ⊧ F) (h l n : M) :
    ∃ w S, Space h l w S ∧ here w S n := by
  obtain ⟨g,e,s,B,d,X,_,S,W,av,pa,seen⟩ := seed_in_model model h l n
  have pack : ∃ w : M, π₁ w = h ∧ Bounded.Store.GroundCode.graph w = g ∧ Bounded.Store.GroundCode.unit w = e ∧ carrier w = s ∧ base w = B := by
    refine ⟨⟪h,(0 : M),g,e,s,B,(0 : M)⟫,?_⟩
    simp [Bounded.Store.GroundCode.graph,Bounded.Store.GroundCode.unit,carrier,base,Bounded.Store.tail]
  obtain ⟨w,rfl,rfl,rfl,rfl,rfl⟩ := pack
  exact ⟨w,S,space_iff.mpr ⟨le_rfl,d.1,pa.available av,W,pa.future⟩,(here_iff d.1).mpr seen⟩

end Cardinals.Triples.Selection.CutTruth
end
