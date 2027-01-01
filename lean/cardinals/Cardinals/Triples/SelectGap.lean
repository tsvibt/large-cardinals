module

public import Cardinals.Triples.CapImage

/-!
# Retaining space below the smaller spine through every move
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 3500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
namespace Prior
open Records OnePair ArithmeticRecord SavedRecord Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax

variable {w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y : V}

namespace TrialOrder
variable (A : Trial V)

namespace Window
variable {s C J I P Q E G R L O : V}

/-- The point can be chosen anew after every move. This handles numerical
bounds too, even when the reflected bound itself is at the base. -/
def Gap (w a : V) :=
  ∃ x ∈ carrier w, ¬leq w x (base w) ∧ ¬leq w (LabelsPA.fieldAt a 5) x

instance gap_def : ℒₒᵣ-relation[V] Gap := by
  unfold Gap
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.and
  · apply Definable.not
    apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := base); infer_instance
  apply Definable.not
  apply DefinableRel₃.comp (P := leq)
  · infer_instance
  · apply DefinableFunction₂.comp (F := LabelsPA.fieldAt) <;> infer_instance
  infer_instance

theorem gap_iff (ha : A.L.valid (point A.t T 0) a) (pos : π₁ a ≠ base A.w) :
    Gap A.w a ↔ ∃ x, A.t.table.lt (point A.t A.B A.H) x ∧
      A.t.table.lt x (point A.t (Cell.spine a) 0) := by
  have sh := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h ha pos
  unfold Gap
  rw [field_eq sh.2.2.1]
  constructor
  · rintro ⟨x,hx,large,low⟩
    let y : Labels (carrier A.w) := ⟨x,hx⟩
    rw [← A.hb] at large
    exact ⟨y,fun bad => large ((A.t.rep.le y (point A.t A.B A.H)).mpr bad),
      fun bad => low ((A.t.rep.le (point A.t (Cell.spine a) 0) y).mpr bad)⟩
  rintro ⟨x,large,low⟩
  refine ⟨x,x.property,?_,fun bad => low ((A.t.rep.le (point A.t (Cell.spine a) 0) x).mp bad)⟩
  rw [← A.hb]
  exact fun bad => large ((A.t.rep.le x (point A.t A.B A.H)).mp bad)

theorem gap_at (mark : Marks A T S a) :
    Gap A.w a ↔ ∃ x, A.t.table.lt (point A.t A.B A.H) x ∧ A.t.table.lt x (point A.t S 0) := by
  rw [gap_iff A mark.1.1 mark.2.1]
  have eq := mark.2.2 0 zero_le
  exact exists_congr fun x => and_congr Iff.rfl
    ⟨fun h => A.t.table.lt_of_lt_of_le h eq.2,fun h => A.t.table.lt_of_lt_of_le h eq.1⟩

theorem move_gap {g : Word A} (pair : Paired A T a d) (gap : Gap A.w a)
    (go : Named.Move A T X g) :
    Gap A.w (A.L.push g (point A.t T 0) (point A.t X 0) a) := by
  obtain ⟨S,O,U,p,f,L,rfl,_⟩ := pair
  have live := go.dst.edge.target.start
  have ha := L.small.1.1
  have pos := L.small.2.1
  have new := A.L.push_valid g ha go.le live
  have sh := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h ha pos
  have up := mt (Cell.is_base A.t 5 A.B A.H A.hb (plain V) A.h ha g go.le live).mp pos
  have sh' := Cell.shape_of A.t 5 A.B A.H A.hb (plain V) A.h new up
  have tie := Cell.Shape.push A.t 5 A.hb sh g go.le live 0 zero_le
  obtain ⟨x,large,low⟩ := (gap_iff A ha pos).mp gap
  exact (gap_iff A new up).mpr ⟨g.fn x,A.t.table.lt_of_lt_of_le large (g.grows x),
    A.t.table.lt_of_lt_of_le (g.map.strict low (A.t.table.tie_ne tie sh'.2.1.start)) tie.1⟩

end Window
end TrialOrder

end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
