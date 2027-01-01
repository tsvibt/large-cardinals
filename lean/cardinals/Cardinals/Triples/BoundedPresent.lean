module

public import Cardinals.Triples.BoundedColumns

/-!
# A uniform arithmetic decoder for the numerical cut

Read the current column from the opaque part of the trial. The
same formula works at all heights and in all tables. In a valid
trial its extension is precisely the initial segment supported
by chains from the base.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

namespace Bounded.Store.GroundCode
open Code Code.Internal IsMapping

def path (w h l C : M) :=
  (∀ i ≤ l, column w h (zget C i)) ∧
    ∀ i j, i < j → j ≤ l → edge w h (zget C i) (zget C j)

instance path_def : ℒₒᵣ-relation₄[M] path := by
  unfold path
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply DefinableRel₃.comp (P := column)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply DefinableRel₄.comp (P := edge)
  · infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  apply DefinableFunction₂.comp (F := zget) <;> infer_instance

def chain (w h l S U : M) :=
  ∃ C, path w h l C ∧ zget C 0 = S ∧ zget C l = U

instance chain_def : ℒₒᵣ-relation₅[M] chain := by
  unfold chain
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₄.comp (P := path) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
    infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := zget) <;> infer_instance
  infer_instance

def level (w : M) := π₁ w - 1
def base (w : M) := π₁ (tail 5 w)
def current (w : M) := π₁ (π₁ (tail 6 w))

instance level_def : ℒₒᵣ-function₁[M] level := by
  unfold level
  definability
instance base_def : ℒₒᵣ-function₁[M] base := by
  have := tail_def (M := M) 5
  unfold base
  definability
instance current_def : ℒₒᵣ-function₁[M] current := by
  have := tail_def (M := M) 6
  unfold current
  definability

def live (w i : M) :=
  ∃ U, chain w (level w) i (base w) U ∧
    ¬cmp false (graph w) (unit w) (entry w (current w) 0) (entry w U (level w))

theorem live_def : ℒₒᵣ-relation[M] live := by
  unfold live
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
  · apply DefinableFunction₁.comp (F := graph); infer_instance
  · apply DefinableFunction₁.comp (F := unit); infer_instance
  · apply DefinableFunction₃.comp (F := entry)
    · infer_instance
    · apply DefinableFunction₁.comp (F := current); infer_instance
    infer_instance
  apply DefinableFunction₃.comp (F := entry)
  · infer_instance
  · infer_instance
  apply DefinableFunction₁.comp (F := level); infer_instance

variable {w : M} (t : Valid false (graph w) (unit w) (carrier w))

theorem chain_iff (h l S U : M) : chain w h l S U ↔ Chain t h l S U := by
  simp only [chain,path,Chain,Path,column_iff t,edge_iff t]

def frame (w : M) (t : Valid false (graph w) (unit w) (carrier w)) : Frame M :=
  ⟨graph w,unit w,carrier w,t,base w,π₁ w,current w⟩

theorem live_iff (i : M) : live w i ↔ (frame w t).live i := by
  simp only [live,chain_iff t,entry_eq t]
  rfl

theorem valid {n h l : M} (room : Ground.Room n h l w) :
    Valid false (graph (core w)) (unit (core w)) (carrier (core w)) := by
  obtain ⟨H,L,g,e,s,B,y,_,_,d,rfl⟩ := room
  simpa only [graph,unit,carrier,core,tail,setTail,pi₁_pair,pi₂_pair] using d.1

/-- Only the remaining test language is supplied by the caller.
Use opaque payload (S,rest) for the current column and other data. -/
def backend (n : M) (tags : Tags M) (rest : M → M → Prop)
    (dt : ℒₒᵣ-relation rest) (locality : Local rest) : Backend n where
  tags := tags
  live := live
  liveDef := live_def
  frame _ room _ _ := ⟨_,live_iff (valid room)⟩
  rest := rest
  restDef := dt
  locality := locality

end Bounded.Store.GroundCode

end Cardinals.Triples.Selection
end
