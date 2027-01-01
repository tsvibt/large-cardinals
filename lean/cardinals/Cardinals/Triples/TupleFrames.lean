module

public import Cardinals.Triples.TupleDomain

/-!
# A single arithmetic choice of assignment frames

The graph of an allowed word is the key used in a matrix frame.
Quantify over the length and word code when checking its meaning.
The chosen frame can therefore vary with a nonstandard tuple length.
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
variable {w : V} {t : Valid false (graph w) (unit w) (carrier w)}
    {b : Labels (carrier w)} {L K : Slots t b} {r i j S U n m a u v x y z k d : V}

def Describes (L : Slots t b) (n d : V) :=
  (∀ x ∈ carrier w, ∀ a, Ok d x a ↔ Accepts L n x a) ∧
  ∀ m u, Allowed t b m u → ∀ x ∈ carrier w, ∀ y, Live w (code w m u) x y →
    ∀ a, Accepts L n x a →
      move d (code w m u) ⟪x,y⟫ a = moved L n ⟪m,u,x,y⟫ a

theorem describes_def (L : Slots t b) : ℒₒᵣ-relation (Describes L) := by
  have := accepts_def L
  have := moved_def L
  unfold Describes
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel₃.comp (P := Ok) <;> infer_instance
    apply DefinableRel₃.comp (P := Accepts L) <;> infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := Allowed t b) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live)
    · infer_instance
    · apply DefinableFunction₃.comp (F := code) <;> infer_instance
    · infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₃.comp (P := Accepts L) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₄.comp (F := move)
    · infer_instance
    · apply DefinableFunction₃.comp (F := code) <;> infer_instance
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance
  apply DefinableFunction₃.comp (F := moved L)
  · infer_instance
  · apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  infer_instance

theorem describes_iff (hb : b.val = base w) : Describes L n d ↔ Frame (domain L n) d := by
  constructor
  · exact fun h => ⟨fun x => h.1 x x.property,fun f x y a ha xy vy =>
      h.2 _ _ f.allowed x x.property y (live_of hb f xy vy) a ha⟩
  intro fr
  refine ⟨fun x hx => fr.valid ⟨x,hx⟩,?_⟩
  intro m u hu x hx y hy a ha
  let f : Action t b := ⟨m,u,hu⟩
  let X : Labels (carrier w) := ⟨x,hx⟩
  let Y : Labels (carrier w) := ⟨y,hy.2.1⟩
  have xy : t.table.le (f.fn X) Y := by
    apply (t.rep.le _ _).mp
    rw [← eval_action f X]
    exact hy.2.2.2
  exact fr.send f X Y a ha xy (fun e => hy.2.2.1 (congrArg Subtype.val e))

theorem frames (h : Bounded L) (hb : b.val = base w) (N : V) :
    ∃ D, ∀ n ≤ N, Frame (domain L n) (zget D n) := by
  obtain ⟨D,g⟩ := array_choice (n := N+1) (describes_def L) (by
    intro j _
    obtain ⟨d,fr⟩ := (bounded h j).frame hb
    exact ⟨d,(describes_iff hb).mpr fr⟩)
  exact ⟨D,fun j hj => (describes_iff hb).mp (g j (le_iff_lt_succ.mp hj))⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
