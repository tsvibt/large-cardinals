module

public import Cardinals.Triples.RecordCompute

/-!
# Parameters evaluated at the current time

A header carries its original parameters. Extracting their present
indices also uses the time. The pullback commutes with both signs
and with rejection, including all simultaneous images.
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
namespace Records
open OnePair
variable {w B H h k x y p u v a z S U f r : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w} {d : LabelsPA.Filter V}
variable {L F K : Slots t (point t B H)}

structure Current (L F : Slots t (point t B H)) where
  get : V → V → V
  defined : ℒₒᵣ-function₂ get
  valid : ∀ x a, L.valid x a → F.valid x (get x a)
  move : ∀ (f : Action t (point t B H)) (x y : Labels (carrier w)) a, L.valid x a →
    t.table.le (f.fn x) y → y ≠ t.table.e →
      get y (L.push f x y a) = F.push f x y (get x a)

namespace Current
variable (P : Current L F)

def withPair (K : Slots t (point t B H)) : Current (L.prod K) (F.prod K) where
  get x a := ⟪P.get x (π₁ a),π₂ a⟫
  defined := by
    have := P.defined
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := P.get)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  valid x a ha := (F.prod_valid K _ _ _).mpr ⟨P.valid _ _ ha.1,ha.2⟩
  move f x y a ha le vy := by
    rw [Layout.prod_any,Slots.prod_push]
    simp only [pi₁_pair,pi₂_pair,P.move f _ _ _ ha.1 le vy]

def pull (A : RankTest F r) : RankTest L r where
  holds S a := A.holds S (P.get (coord t S 0) a)
  defined := by
    have := P.defined
    have := A.defined
    apply DefinableRel.comp (P := A.holds)
    · infer_instance
    apply DefinableFunction₂.comp (F := P.get)
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    infer_instance
  image := by
    intro S U a src dst ha f send yes
    change A.holds U (P.get (point t U 0) (L.push f (point t S 0) (point t U 0) a))
    rw [P.move f _ _ _ ha (send 0 zero_le).1 dst.start]
    exact A.image src dst (P.valid _ _ ha) f send yes
  grow := by
    intro S U a src dst ha up yes
    change A.holds U (P.get (point t U 0) (L.extend (point t S 0) (point t U 0) a))
    rw [Slots.extend,P.move _ _ _ _ ha (by simpa using up.mono zero_le) dst.start]
    exact A.grow src dst (P.valid _ _ ha) up yes

theorem denial (A : RankTest F r) (ok : L.valid (point t S 0) a) :
    (P.pull A).K.holds S a ↔ A.K.holds S (P.get (coord t S 0) a) := by
  apply Plan.rejection
  intro f U col send
  change A.holds U (P.get (point t U 0) (L.push f (point t S 0) (point t U 0) a)) ↔ _
  rw [P.move f _ _ _ ok (send 0 zero_le).1 col.start]
  exact Iff.rfl

end Current

end Records
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
