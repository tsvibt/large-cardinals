module

public import Cardinals.Triples.NamedReserve

/-!
# Deciding an initial segment of the request codes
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
namespace Named

variable {s P E G J I L M : V} {A : Trial V}

namespace Tokens
variable {R : V → V → Prop} {C : Condition V m s} {F₀ : Page V}

/-- The sign may vary between realizations but is retained on a move. -/
def settled (N m s u : V) : Condition V m s where
  holds A D b F₀ := ∀ x < u, ∀ ok : Legal N s x, ∃ yes,
    (sign m (π₁ x) (refs ok) yes).holds A D b F₀
  carry := by
    intro M D b F₀ F₁ g shift old x hx ok
    obtain ⟨yes,hit⟩ := old x hx ok
    exact ⟨yes,(sign m (π₁ x) (refs ok) yes).carry shift hit⟩

def complete (N s u v : V) :=
  ∀ x < u, Legal N s x → sat N s v ⟪x,0⟫ ∨ sat N s v ⟪x,1⟫

theorem complete_def (N s : V) : ℒₒᵣ-relation (complete N s) := by
  have := legal_def N s
  have := sat_def N s
  unfold complete
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply Definable.imp
  · apply DefinablePred.comp (P := Legal N s); infer_instance
  apply Definable.or
  all_goals
    apply DefinableRel.comp (P := sat N s)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance

theorem tag_iff (run : Realizes R N C A D b F₀) (ok : Legal N s x) (z : V) :
    (demand m ok z).holds A D b F₀ ↔ sat N s (frame D b F₀.col F₀.names) ⟪x,z⟫ := by
  rw [demand_iff run ok,sat_frame,pi₁_pair,pi₂_pair]
  exact ⟨fun h => ⟨ok,h⟩,fun h => h.2⟩

theorem settled_iff (run : Realizes R N C A D b F₀) (u : V) :
    (settled N m s u).holds A D b F₀ ↔ complete N s u (frame D b F₀.col F₀.names) := by
  constructor
  · intro hit x hx ok
    obtain ⟨yes,h⟩ := hit x hx ok
    cases yes with
    | true => exact .inl ((tag_iff run ok 0).mp (by simpa [demand,side] using h))
    | false => exact .inr ((tag_iff run ok 1).mp (by simpa [demand,side] using h))
  intro hit x hx ok
  rcases hit x hx ok with pos | neg
  · exact ⟨side (0 : V),(tag_iff run ok 0).mpr pos⟩
  exact ⟨side (1 : V),(tag_iff run ok 1).mpr neg⟩

theorem settle_next (run : Realizes R N C A D b F₀)
    (hit : complete N s i (frame D b F₀.col F₀.names))
    (path : Chain A.t A.h (blocks A.h (twiceCost (k+1))) F₀.col W) :
    ∃ (F₁ : Page V), ∃ Z, F₁.codes = F₀.codes ∧ Realizes R N C A D b F₁ ∧
      complete N s (i+1) (frame D b F₁.col F₁.names) ∧
      Chain A.t A.h (blocks A.h k) F₁.col Z := by
  by_cases ok : Legal N s i
  · have old : Realizes R N (C.both (settled N m s i)) A D b F₀ :=
      ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,
        run.seen,(settled_iff run i).mpr hit⟩
    obtain ⟨F₁,yes,Z,eq,next,tail⟩ := sign_step old ok.1 ok.2.1 (refs ok) path
    have base : Realizes R N C A D b F₁ :=
      ⟨next.rel,next.baseCol,next.bank,next.av,next.ledger,next.below,next.names,next.seen.1.1⟩
    refine ⟨F₁,Z,eq,base,(settled_iff base (i+1)).mp ?_,tail⟩
    intro x hx good
    rcases (lt_succ_iff_le.mp hx).lt_or_eq with lt | rfl
    · exact next.seen.1.2 x lt good
    exact ⟨yes,next.seen.2⟩
  have le : k ≤ twiceCost (k+1) :=
    le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  obtain ⟨Z,front,_⟩ := path.split_at (mul_le_mul_of_nonneg_left le zero_le)
  refine ⟨F₀,Z,rfl,run,?_,front⟩
  intro x hx good
  rcases (lt_succ_iff_le.mp hx).lt_or_eq with lt | rfl
  · exact hit x lt good
  exact (ok good).elim


end Tokens
end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
