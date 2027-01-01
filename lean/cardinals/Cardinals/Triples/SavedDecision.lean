module

public import Cardinals.Triples.SavedAbsent

/-!
# Exact signed evaluation when witnesses can be chosen within the support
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
namespace SavedRecord
open Records OnePair ArithmeticRecord
variable {w B H h x y z u v a p q i j r s f g c b X Y S T U A O W Z m n k : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {hb : (point t B H).val = base w}

namespace Common
open Signs
variable (D : Trial V)

def Has (R : V → V → Prop) (k m n : V) := ∃ b, commonValue R k m n b

def Enough (R : V → V → Prop) (s k m n : V) :=
  Has R k m n → ∃ b ≤ s, commonValue R k m n b

theorem signs_exact (support : Supports D T W s)
    (a0 : D.Number T k q) (a1 : D.Number T m u) (a2 : D.Number T n v)
    (bound : Enough D.rel s k m n) :
    ((job D).Y.pos.holds T ⟪q,u,v⟫ ↔ Has D.rel k m n) ∧
    ((job D).Y.neg.holds T ⟪q,u,v⟫ ↔ ¬Has D.rel k m n) := by
  have pos (h : Has D.rel k m n) : (job D).Y.pos.holds T ⟪q,u,v⟫ := by
    obtain ⟨b,small,hit⟩ := bound h
    obtain ⟨_,a3⟩ := support.2.2.2.1 _ small
    exact yes D a0 a1 a2 a3 hit
  have neg (h : ¬Has D.rel k m n) := absent D a0 a1 a2 h
  obtain ⟨_,path,_⟩ := support.2.1.split_at (lt_add_one _).le
  have clash := (safe D support.2.2.1.1).direct support.1 path (input D a0 a1 a2) rfl
  refine ⟨⟨?_,pos⟩,⟨fun no h => clash ⟨pos h,no⟩,neg⟩⟩
  intro hit
  by_contra h
  exact clash ⟨hit,neg h⟩

theorem answers (support : Supports D T W s) (result : (job D).Result (unary 0) T q i)
    (a0 : D.Number T k q) (a1 : D.Number T m u) (a2 : D.Number T n v)
    (bound : Enough D.rel s k m n) :
    (Has D.rel k m n → ¬D.rows.pos.K.holds T ⟪i,u,v⟫) ∧
    (¬Has D.rel k m n → ¬D.rows.pos.holds T ⟪i,u,v⟫) := by
  have hz : D.K.valid (point D.t T 0) ⟪u,v⟫ :=
    (D.L.prod_valid D.L _ _ _).mpr ⟨a1.1,a2.1⟩
  have left : D.E.holds T (π₁ ⟪u,v⟫) := by rw [pi₁_pair]; exact a1.2.1
  have right : D.E.holds T (π₂ ⟪u,v⟫) := by rw [pi₂_pair]; exact a2.2.1
  have low : ¬Outside D.w i ⟪u,v⟫ := by
    rw [Outside,pi₁_pair,pi₂_pair,a1.2.2.1,a2.2.2.1]
    exact fun bad => bad.elim result.2.2.2.1 result.2.2.2.1
  have e := (job D).exclusions result support.2.1 hz left right low
  have signs := signs_exact D support a0 a1 a2 bound
  exact ⟨fun h => e.1 (signs.1.mpr h),fun h => e.2 (signs.2.mpr h)⟩

end Common

end SavedRecord
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
