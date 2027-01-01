module

public import Cardinals.Triples.TupleTerms

/-!
# Pullback of primitive tests to assignments

A projection transports every valid assignment to a valid tuple of
arguments and commutes with all allowed actions. This also transports
denial, whose witnesses quantify over actions.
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
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection

structure Projection (L K : Slots t (point t B H)) where
  fn : V → V
  defined : ℒₒᵣ-function₁ fn
  valid : ∀ x a, L.valid x a → K.valid x (fn a)
  push : ∀ (f : Action t (point t B H)) (x y : Labels (carrier w)) a,
    L.valid x a → t.table.le (f.fn x) y → y ≠ t.table.e →
      fn (L.push f x y a) = K.push f x y (fn a)

namespace Projection

variable (P : Projection L K)

def pull (A : RankTest K r) : RankTest L r where
  holds S a := A.holds S (P.fn a)
  defined := by
    have := P.defined
    have := A.defined
    apply DefinableRel.comp (P := A.holds)
    · infer_instance
    apply DefinableFunction₁.comp (F := P.fn); infer_instance
  image c d ha f eq yes := by
    rw [P.push f _ _ _ ha (eq 0 zero_le).1 d.start]
    exact A.image c d (P.valid _ _ ha) f eq yes
  grow c d ha rise yes := by
    unfold Slots.extend
    rw [P.push _ _ _ _ ha (by simpa only [Action.unit_apply] using rise.mono zero_le) d.start]
    exact A.grow c d (P.valid _ _ ha) rise yes

theorem denial (A : RankTest K r) (ha : L.valid (point t S 0) a) :
    (P.pull A).K.holds S a ↔ A.K.holds S (P.fn a) := by
  constructor
  · rintro no ⟨f,U,z,col,send,hit⟩
    apply no
    refine ⟨f,U,z,col,send,?_⟩
    change A.holds U (P.fn (L.push f (point t S 0) (point t U 0) a))
    rwa [P.push _ _ _ _ ha (send 0 zero_le).1 col.start]
  rintro no ⟨f,U,z,col,send,hit⟩
  apply no
  refine ⟨f,U,z,col,send,?_⟩
  change A.holds U (P.fn (L.push f (point t S 0) (point t U 0) a)) at hit
  rwa [P.push _ _ _ _ ha (send 0 zero_le).1 col.start] at hit

def signs (F : Signs K r) : Signs L r := ⟨P.pull F.pos,P.pull F.neg⟩

theorem safe {C : RankTest K h} {A : RankTest L h} {F : Signs K r}
    (old : Safe C F m)
    (keep : ∀ S a, L.valid (point t S 0) a → A.holds S a → C.holds S (P.fn a)) :
    Safe A (P.signs F) m := by
  constructor
  · intro S W a av path ha held hit
    exact old.direct av path (P.valid _ _ ha) (keep _ _ ha held) hit
  intro S W a av path ha held hit
  exact old.dual av path (P.valid _ _ ha) (keep _ _ ha held)
    ⟨(P.denial _ ha).mp hit.1,(P.denial _ ha).mp hit.2⟩

end Projection

def arguments (L : Slots t (point t B H)) (D n v : V)
    (l : position n (v.[0]) < width D n) (r : position n (v.[1]) < width D n) :
    Projection (domain L (width D n)) (L.prod L) where
  fn := argsAt n v
  defined := by apply DefinableFunction₃.comp (F := argsAt) <;> infer_instance
  valid x a ha := (L.prod_valid L _ _ _).mpr ⟨ha.2 _ l,ha.2 _ r⟩
  push f x y a _ _ _ := by
    unfold argsAt
    rw [Slots.prod_push,push_item _ _ _ _ _ l,push_item _ _ _ _ _ r]

def twoQualified (E : RankTest L r) (le : r ≤ h) : RankTest (L.prod L) h :=
  ((E.left L).both (fresh L E)).raise le

theorem on_arguments {E : RankTest L r} {le : r ≤ h}
    {F : Signs (L.prod L) (1+1)} (ok : Safe (twoQualified E le) F (0+1))
    (l : position n (v.[0]) < width D n) (r : position n (v.[1]) < width D n) :
    Safe ((allTest E (width D n)).raise le) ((arguments L D n v l r).signs F) (0+1) := by
  apply Projection.safe _ ok
  intro S a _ held
  change E.holds S (π₁ (argsAt n v a)) ∧ E.holds S (π₂ (argsAt n v a))
  simp only [argsAt,pi₁_pair,pi₂_pair]
  exact ⟨held _ l,held _ r⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
