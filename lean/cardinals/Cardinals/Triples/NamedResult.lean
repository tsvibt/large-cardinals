module

public import Cardinals.Triples.NamedQuery

/-!
# Two decisions and a definite record reading from F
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

variable {R : V → V → Prop} {C : Condition V m s} {F₀ : Page V}
    {args : Args V s n} {yes : Bool}

/-- The common realization keeps both reading paths and a further
height-dependent reserve. -/
theorem Open.paths (op : Open R N C) (h k : V) :
    ∃ (A : Trial V) (D b : V) (F₀ : Page V) (W Z Y : V),
      Realizes R N C A D b F₀ ∧ h ≤ A.h ∧
      Chain A.t A.h (cost A.h+1) F₀.col W ∧ Chain A.t A.h (cost A.h+1) W Z ∧
      Chain A.t A.h (blocks A.h k) Z Y := by
  obtain ⟨M,D,b,F₀,B,run,high,chain⟩ := op h (k+1)
  rw [insert_blocks] at chain
  have le : (cost M.h+1+(cost M.h+1))+blocks M.h k ≤
      insertLength M.h (blocks M.h k)+1 := by
    rw [add_assoc (cost M.h+1)]
    exact le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  obtain ⟨Y,front,_⟩ := chain.split_at le
  obtain ⟨Z,paths,spare⟩ := front.split_add
  obtain ⟨W,one,two⟩ := paths.split_add
  exact ⟨M,D,b,F₀,W,Z,Y,run,high,one,two,spare⟩

/-- A chosen sign determines the literal row answer for every realization
with the two reading paths. Both signs cannot be present there. -/
theorem Open.query_record (op : Open R N (save C c args)) (ok : allowedCode N c n)
    (hi : i < s) (hj : j < s) :
    ∃ yes, Open R N ((save C c args).both (sign (m+1) c (args.query hi hj) yes)) ∧
      ∀ (A : Trial V) (D b : V) (F₀ : Page V) (W Z : V),
        Realizes R N ((save C c args).both (sign (m+1) c (args.query hi hj) yes)) A D b F₀ →
        Chain A.t A.h (cost A.h+1) F₀.col W → Chain A.t A.h (cost A.h+1) W Z →
        ReadsAt A b c n F₀.col W (tupleOf F₀.entries m) (zget F₀.names s)
          ⟪zget F₀.names i,zget F₀.names j⟫ yes := by
  obtain ⟨answer,open'⟩ := op.select_sign ok.1 ok.2 (args.query hi hj)
  exact ⟨answer,open',fun _ _ _ _ _ _ run => read hi hj run⟩

/-- Start with any internal history. The second command sees the first
answer and its new address. A new record can then take both names as
parameters and be read on the two names. The record sign, like both
command answers, is chosen before the future demands. -/
theorem in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m : V) (P : V → V) (req : ∀ D, RequestsAt N s m D (P D))
    (Q : Ask V (s+1+m) i r) (next : Bool → Ask V (s+1+m+1) j l)
    (ok : allowedCode N c n) (input : Bool → Bool → Args V (s+1+m+1+1) n) :
    ∃ yes second positive,
      let base := initial s m P req
      let prior := (next yes).add (Q.add base yes) second
      let names := s+1+m
      let args := input yes second
      let query := args.query ((lt_add_one names).trans (lt_add_one _)) (lt_add_one (names+1))
      let finalState := (save prior c args).both (sign (m+1) c query positive)
      Open R N finalState ∧
      ∀ h k, ∃ (A : Trial V) (D b : V) (F₀ : Page V) (W Z Y : V),
        Realizes R N finalState A D b F₀ ∧ h ≤ A.h ∧
        Chain A.t A.h (cost A.h+1) F₀.col W ∧ Chain A.t A.h (cost A.h+1) W Z ∧
        Chain A.t A.h (blocks A.h k) Z Y ∧
        ReadsAt A b c n F₀.col W (tupleOf F₀.entries m) (zget F₀.names (names+1+1))
          ⟪zget F₀.names names,zget F₀.names (names+1)⟫ positive := by
  obtain ⟨yes,second,decided⟩ := Q.twice (initial_open model R ar N s m P req) next
  have saved := decided.save_record ok (input yes second)
  obtain ⟨positive,open',answer⟩ := saved.query_record ok
    ((lt_add_one (s+1+m)).trans (lt_add_one _)) (lt_add_one (s+1+m+1))
  refine ⟨yes,second,positive,open',?_⟩
  intro h k
  obtain ⟨M,D,b,F₀,W,Z,Y,run,high,one,two,spare⟩ := open'.paths h k
  exact ⟨M,D,b,F₀,W,Z,Y,run,high,one,two,spare,answer _ _ _ _ _ _ run one two⟩

end Named
end TrialOrder
end Prior
end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
