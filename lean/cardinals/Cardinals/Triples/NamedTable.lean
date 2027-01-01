module

public import Cardinals.Triples.NamedCommands
public import Cardinals.Triples.SelectionFinite

/-!
# A coded table of answers and a single uniform record sign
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

/-- Membership stores the positive requests, with no other bits set.
On legal requests below u, nonmembership is exactly the negative bit. -/
def Answers (N s u v S : V) :=
  (∀ x, x ∈ S ↔ x < u ∧ sat N s v ⟪x,0⟫) ∧
  ∀ x < u, Legal N s x → (x ∉ S ↔ sat N s v ⟪x,1⟫)

theorem answers (run : Realizes R N C A D b F₀)
    (hit : (settled N m s u).holds A D b F₀)
    (path : Chain A.t A.h (cost A.h+1) F₀.col W) :
    ∃ S, Answers N s u (frame D b F₀.col F₀.names) S := by
  have := sat_def N s
  have dp : ℒₒᵣ-predicate[V] (fun x => sat N s (frame D b F₀.col F₀.names) ⟪x,0⟫) := by
    apply DefinableRel.comp (P := sat N s)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  obtain ⟨S,mem⟩ := finite_part dp u
  refine ⟨S,mem,?_⟩
  intro x hx ok
  have both := (settled_iff run u).mp hit x hx ok
  have le : A.h ≤ cost A.h+1 := by
    unfold cost unary
    exact ((le_add_self.trans le_add_self).trans le_self_add).trans le_self_add
  constructor
  · intro absent
    exact both.resolve_left (fun pos => absent ((mem x).mpr ⟨hx,pos⟩))
  exact fun neg present => incompatible run ok path le ((mem x).mp present).2 neg

variable {args : Args V s n} {yes : Bool}

def withQuery (N : V) (C : Condition V m s) (c : V) (args : Args V s n)
    (hi : i < s) (hj : j < s) (u : V) (yes : Bool) :=
  (save (C.both (settled N m s u)) c args).both (sign (m+1) c (args.query hi hj) yes)

theorem smaller {hi : i < s} {hj : j < s} (le : u ≤ v)
    (op : Open R N (withQuery N C c args hi hj v yes)) :
    Open R N (withQuery N C c args hi hj u yes) := by
  intro h k
  obtain ⟨M,D,b,F₀,W,run,high,path⟩ := op h k
  exact ⟨M,D,b,F₀,W,⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,
    ⟨⟨run.seen.1.1.1,fun x hx => run.seen.1.1.2 x (hx.trans_le le)⟩,run.seen.1.2⟩,
    run.seen.2⟩,high,path⟩

/-- Fix the distinguished query's answer even before choosing how
many other requests to decide. The remaining signs can vary. -/
theorem uniform (test : Local C) (op : Open R N C) (ok : allowedCode N c n)
    (args : Args V s n) (hi : i < s) (hj : j < s) :
    ∃ yes, ∀ u, Open R N (withQuery N C c args hi hj u yes) := by
  by_cases all : ∀ u, Open R N (withQuery N C c args hi hj u true)
  · exact ⟨true,all⟩
  obtain ⟨v,miss⟩ := not_forall.mp all
  refine ⟨false,?_⟩
  intro u
  obtain ⟨z,hz,_⟩ := ((batch test op (u+v)).save_record ok args).query_record ok hi hj
  have hit : Open R N (withQuery N C c args hi hj (u+v) z) := hz
  cases z with
  | true => exact (miss (smaller le_add_self hit)).elim
  | false => exact smaller le_self_add hit


end Tokens
end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
