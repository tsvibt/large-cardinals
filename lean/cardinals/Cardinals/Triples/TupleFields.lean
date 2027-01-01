module

public import Cardinals.Triples.TuplePull
public import Cardinals.Triples.TupleTables
public import Cardinals.Triples.TupleFrames

/-!
# Field addresses for the compiler

The assignment frame uses the full width. The table of the witness
guard uses the next frame. Atomic data uses the current frame and
the full payload with its sign bit.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w B H h n m r S U a u v x y z i j k D N d : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)}
open Signs

def guardTest (E : RankTest L r) (_key S a : V) := E.holds S (π₂ a)

theorem guardTest_def (E : RankTest L r) : ℒₒᵣ-relation₃ (guardTest E) := by
  have := E.defined
  unfold guardTest
  apply DefinableRel.comp (P := E.holds)
  · infer_instance
  apply DefinableFunction₁.comp (F := pi₂); infer_instance

def frameAt (T D n : V) := zget T (width D n)

instance frameAt_def : ℒₒᵣ-function₃[V] frameAt := by
  unfold frameAt
  apply DefinableFunction₂.comp (F := zget)
  · infer_instance
  apply DefinableFunction₂.comp (F := width) <;> infer_instance

def fields (E : RankTest L r) (Q : V → V → V → Prop)
    (D h T d z : V) :=
  let c := carrier w
  let tag := π₁ z
  let u := π₂ z
  Syntax.mux tag 0 (frameAt T D u)
    (Syntax.mux tag 1 d
    (Syntax.mux tag 2 (tabulate (Every E) c h (width D u) (frameAt T D u))
    (Syntax.mux tag 3 (tabulate (guardTest E) c h u (frameAt T D (u+1)))
    (Syntax.mux tag 4 (tabulate Q c h u (frameAt T D (π₁ u))) w))))

theorem fields_def (E : RankTest L r) {Q : V → V → V → Prop}
    (ar : ℒₒᵣ-relation₃ Q) (D h T d : V) : ℒₒᵣ-function₁ (fields E Q D h T d) := by
  let c := carrier w
  have := tabulate_def (every_def E) c h
  have := tabulate_def (guardTest_def E) c h
  have := tabulate_def ar c h
  unfold fields
  apply DefinableFunction₄.comp (F := Syntax.mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₃.comp (F := frameAt)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₄.comp (F := Syntax.mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₄.comp (F := Syntax.mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := tabulate (Every E) c h)
    · apply DefinableFunction₂.comp (F := width)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₃.comp (F := frameAt)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableFunction₄.comp (F := Syntax.mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := tabulate (guardTest E) c h)
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₃.comp (F := frameAt)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply DefinableFunction₄.comp (F := Syntax.mux)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · infer_instance
  · apply DefinableFunction₂.comp (F := tabulate Q c h)
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₃.comp (F := frameAt)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  infer_instance

variable (E : RankTest L r) (Q : V → V → V → Prop)

theorem field_domain (D h T d n : V) : fields E Q D h T d ⟪0,n⟫ = frameAt T D n := by
  norm_num [fields,Syntax.mux]

theorem field_extra (D h T d n : V) : fields E Q D h T d ⟪1,n⟫ = d := by
  norm_num [fields,Syntax.mux]

theorem field_context (D h T d n : V) : fields E Q D h T d ⟪2,n⟫ =
    tabulate (Every E) (carrier w) h (width D n) (frameAt T D n) := by
  norm_num [fields,Syntax.mux]

theorem field_guard (D h T d n : V) : fields E Q D h T d ⟪3,n⟫ =
    tabulate (guardTest E) (carrier w) h n (frameAt T D (n+1)) := by
  norm_num [fields,Syntax.mux]

theorem field_atom (D h T d n : V) (v j : V) : fields E Q D h T d ⟪4,n,v,j⟫ =
    tabulate Q (carrier w) h ⟪n,v,j⟫ (frameAt T D n) := by
  norm_num [fields,Syntax.mux]

theorem field_world (D h T d : V) : fields E Q D h T d ⟪5,0⟫ = w := by
  norm_num [fields,Syntax.mux]

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
