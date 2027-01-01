module

public import Cardinals.Triples.RawSeek

/-!
# Discard the accumulated witness conditions after updating the reference
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m s}
variable {t : V} {Q : Condition V m t}

/-- For another search it suffices to keep the original tests and the
current reference. The old record array and its length do not change. -/
theorem project (ht : s ≤ t) (test : Test R ar N D C)
    (act : Active R ar N D (added N v C ht Q) w) :
    Active R ar N D (C.more le_rfl ht) w := by
  obtain ⟨size,_,base,op⟩ := act
  refine ⟨size,⟨test.more ht⟩,?_,?_⟩
  · obtain ⟨M,d,b,F₀,Y,rfl,run,high,path⟩ := base
    exact ⟨M,d,b,F₀,Y,rfl,⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,
      run.seen.1,run.seen.2.1.1⟩,high,path⟩
  intro h k
  obtain ⟨M,d,b,F₀,Y,run,high,path⟩ := op h k
  exact ⟨M,d,b,F₀,Y,⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,run.names,
    run.seen.1,run.seen.2.1.1.1,run.seen.2.2⟩,high,path⟩

theorem same_sat (ok : Tokens.Legal N s x) (good : Tokens.Legal N t x) (w z : V) :
    Tokens.sat N s w ⟪x,z⟫ ↔ Tokens.sat N t w ⟪x,z⟫ := by
  simp only [Tokens.sat,pi₁_pair,ok,good]

/-- Literal reading of a lock on a smaller array. -/
theorem restrict_lock {A : Trial V} {F₀ : Page V} (ht : s ≤ t)
    (run : Realizes R N (C.more le_rfl ht) A D b F₀)
    (keep : (lock N m t w).holds A D b F₀) (same : Complete N s v w) :
    (lock N m s v).holds A D b F₀ := by
  have old : Realizes R N C A D b F₀ :=
    ⟨run.rel,run.baseCol,run.bank,run.av,run.ledger,run.below,
      fun _ hi => run.names _ (hi.trans_le ht),run.seen⟩
  intro x ok
  have good : Tokens.Legal N t x := ⟨ok.1,ok.2.1,fun i => (ok.2.2 i).trans_le ht⟩
  have lower (z : V) (hit : (Tokens.demand m good z).holds A D b F₀) :
      (Tokens.demand m ok z).holds A D b F₀ :=
    (Tokens.demand_iff old ok z).mpr ((Tokens.demand_iff run good z).mp hit)
  have eq := (same x ok).1.trans (same_sat ok good w 0)
  exact ⟨fun yes => lower _ ((keep x good).1 (eq.mp yes)),
    fun no => lower _ ((keep x good).2 (fun hit => no (eq.mpr hit)))⟩

/-- The coding of a token allows any nonzero negative tag. -/
theorem tag_normal (N s w x z : V) :
    Tokens.sat N s w ⟪x,z⟫ ↔
    if z = 0 then Tokens.sat N s w ⟪x,0⟫ else Tokens.sat N s w ⟪x,1⟫ := by
  by_cases h : z = 0
  · rw [ite_eq_left h,h]
  rw [ite_eq_right h]
  simp [Tokens.sat,Tokens.accepts,h]

/-- A whole set of signed requirements witnessed at the reference
survives every locking of that reference. -/
theorem hits_of_lock {C : Condition V m s} {A : Trial V} {F₀ : Page V}
    (base : Tokens.room R N C 0 1 w) (run : Realizes R N C A D b F₀)
    (keep : (lock N m s w).holds A D b F₀) (hit : hits N s S w) :
    hits N s S (Tokens.frame D b F₀.col F₀.names) := by
  obtain ⟨M,d,B,F₁,Z,rfl,first,_,path⟩ := base
  have long : M.h ≤ blocks M.h 1 := by simpa only [zero_add] using height_blocks M.h 0
  intro p hp
  obtain ⟨x,z,rfl⟩ : ∃ x z, p = ⟪x,z⟫ := ⟨π₁ p,π₂ p,(pair_unpair p).symm⟩
  have ans := hit _ hp
  have ok : Tokens.Legal N s x := by simpa only [pi₁_pair] using ans.1
  have both := (lock_iff run).mp keep x ok
  rw [tag_normal] at ans ⊢
  by_cases hz : z = 0
  · rw [ite_eq_left hz] at ans ⊢
    exact both.1 ans
  rw [ite_eq_right hz] at ans ⊢
  exact both.2 fun pos => Tokens.incompatible first ok path long pos ans

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
