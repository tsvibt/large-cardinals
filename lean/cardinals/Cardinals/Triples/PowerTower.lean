module

public import Cardinals.Triples.PowerMeaning
public import Cardinals.Triples.PowerExtend
public import Cardinals.Triples.ClauseLower

/-!
# Three truth records reserve a fixed interval for later copies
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
variable {R : V → V → Prop} {ar : ℒₒᵣ-relation R} {C : Condition V m a}

def tower (C : Condition V m a) (pos : 0 < a) : Condition V (m+1+1+1) (a+1+1+1) :=
  save (save (save C qqVerum (trivialArgs pos)) qqVerum
    (trivialArgs (zero_le.trans_lt (lt_add_one a)))) qqVerum
    (trivialArgs (zero_le.trans_lt (lt_add_one (a+1))))

def towerTest (tc : Test R ar N D C) (pos : 0 < a) : Test R ar N D (tower C pos) :=
  ((tc.saved qqVerum (trivialArgs pos)).saved qqVerum
    (trivialArgs (zero_le.trans_lt (lt_add_one a)))).saved qqVerum
    (trivialArgs (zero_le.trans_lt (lt_add_one (a+1))))

theorem tower_open (op : Open R N (restrict R ar N D C)) (pos : 0 < a)
    (top : qqVerum+(0+1+1) ≤ N) : Open R N (restrict R ar N D (tower C pos)) := by
  have ok : allowedCode N qqVerum 0 := ⟨top,by simp⟩
  exact save_open (save_open (save_open op ok _) ok _) ok _

theorem tower_root (root : Rooted C) (pos : 0 < a) : Rooted (tower C pos) :=
  fun M d b F₀ h => root M d b F₀ h.1.1.1

def CollectorAt (C : Condition V m a) (y : V) :=
  ∀ (M : Trial V) (d b : V) (F₀ : Page V), C.holds M d b F₀ →
    ∃ i < m, ∃ hy : 0 < y, Entry M d i qqVerum (trivialArgs hy) F₀

theorem tower_at (C : Condition V m a) (pos : 0 < a) (ht : a+1+1+1 ≤ s) :
    CollectorAt ((tower C pos).more le_rfl ht) (a+1+1) :=
  fun _ _ _ _ seen => ⟨m+1+1,lt_add_one _,zero_le.trans_lt (lt_add_one _),seen.2⟩

theorem tower_space (C : Condition V m a) (pos : 0 < a) (hx : x < a)
    (ht : a+1+1+1 ≤ s) : SpaceFor R N ((tower C pos).more le_rfl ht) x (a+1+1) := by
  intro M d b F₀ Y run path
  obtain ⟨Z,front,_⟩ := path.split_at (read_blocks M.h 0)
  obtain ⟨U,first,second⟩ := front.split_add
  have e₁ : Entry M d m qqVerum (trivialArgs pos) F₀ := run.seen.1.1.2
  have e₂ : Entry M d (m+1) qqVerum (trivialArgs (zero_le.trans_lt (lt_add_one a))) F₀ :=
    run.seen.1.2
  have e₃ : Entry M d (m+1+1) qqVerum
      (trivialArgs (zero_le.trans_lt (lt_add_one (a+1)))) F₀ := run.seen.2
  have h₂ := (lt_add_one (m+1)).trans (lt_add_one _)
  have law₁ := ledger_read M run.ledger ((lt_add_one m).trans h₂) first second
  have law₂ := ledger_read M run.ledger h₂ first second
  have low := e₁.range x hx
  have mid := e₂.range a (lt_add_one _)
  have high := e₃.range (a+1) (lt_add_one _)
  rw [e₁.out] at law₁ low
  rw [e₂.out] at law₂ mid
  rw [e₃.out] at high
  exact ⟨_,_,e₂.names a (lt_add_one _),e₃.names (a+1) (lt_add_one _),
    law₁.2.2.1,law₂.2.2.1,low,mid,high⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
