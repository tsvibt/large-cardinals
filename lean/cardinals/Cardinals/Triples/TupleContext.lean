module

public import Cardinals.Triples.TupleDomain
public import Cardinals.Triples.SyntaxPrimitive

/-!
# Qualification of all coordinates

A fixed unary qualification suffices. The unary guard on an
extended environment reads the newly appended coordinate only.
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
section
variable {w B H h n m r S U a u v x y z i j k D N d : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)}
open Signs

def Every (E : RankTest L r) (m S a : V) := ∀ i < m, E.holds S (item a i)

theorem every_def (E : RankTest L r) : ℒₒᵣ-relation₃ (Every E) := by
  have := E.defined
  unfold Every
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel.comp (P := E.holds)
  · infer_instance
  apply DefinableFunction₂.comp (F := item) <;> infer_instance

def allTest (E : RankTest L r) (m : V) : RankTest (domain L m) r where
  holds := Every E m
  defined := by
    have := every_def E
    apply DefinableRel₃.comp (P := Every E) <;> infer_instance
  image c d ha f eq h i hi := by
    rw [push_item _ _ _ _ _ hi]
    exact E.image c d (ha.2 _ hi) f eq (h i hi)
  grow c d ha rise h i hi := by
    rw [extend_item _ _ _ _ hi]
    exact E.grow c d (ha.2 _ hi) rise (h i hi)

def fresh (L : Slots t (point t B H)) (E : RankTest K r) : RankTest (L.prod K) r where
  holds S a := E.holds S (π₂ a)
  defined := by
    have := E.defined
    apply DefinableRel.comp (P := E.holds)
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  image c d ha f eq h := by
    simpa only [Slots.push,Slots.prod,pi₂_pair] using E.image c d ha.2 f eq h
  grow c d ha up h := by
    simpa only [Slots.extend,Slots.push,Slots.prod,pi₂_pair] using E.grow c d ha.2 up h

end

variable {p B H h n m r S U a u v x y z i j k D N d : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {L K : Slots t (point t B H)}
open Signs

def scope (E : RankTest L r) (rh : r ≤ h) (m : V) : Syntax.Scope t B H h :=
  ⟨domain L m,(allTest E m).raise rh⟩

theorem scope_ext {A C : Syntax.Scope t B H h} (dom : A.dom = C.dom)
    (tests : A.ctx.holds = C.ctx.holds) : A = C := by
  rcases A with ⟨l,⟨a,_,_,_⟩⟩
  rcases C with ⟨k,⟨c,_,_,_⟩⟩
  change l = k at dom
  change a = c at tests
  subst k
  subst c
  rfl

theorem scope_next (E : RankTest L r) (rh : r ≤ h) (m : V) :
    scope E rh (m+1) = (scope E rh m).enlarge (fresh (domain L m) E) rh := by
  apply scope_ext (domain_next L m)
  funext S a
  apply propext
  change (∀ i < m+1, E.holds S (item a i)) ↔ Every E m S (π₁ a) ∧ E.holds S (π₂ a)
  rw [split_all]
  simp only [Every,item_shift,item_zero]

def width (D n : V) := D+1+n

instance width_def : ℒₒᵣ-function₂[V] width := by
  unfold width
  apply DefinableFunction₂.comp (F := (· + ·))
  · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  infer_instance

theorem width_next (D n : V) : width D (n+1) = width D n+1 := by
  unfold width
  exact (add_assoc (D+1) n 1).symm

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
