module

public import Cardinals.Triples.RawTable

/-!
# A repeatable coherent extension by any legal record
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
variable {A : Trial V} {F₀ : Page V}

/-- With a sufficiently long path even the reverse implications hold. -/
theorem exact_of_lock (run : Realizes R N C A D b F₀)
    (keep : (lock N m s v).holds A D b F₀)
    (path : Chain A.t A.h (blocks A.h (k+1)) F₀.col Y) :
    Complete N s v (Tokens.frame D b F₀.col F₀.names) := by
  intro x ok
  have both := (lock_iff run).mp keep x ok
  have conflict := Tokens.incompatible run ok path (height_blocks A.h k)
  exact ⟨⟨both.1,fun pos => Classical.byContradiction fun no => conflict pos (both.2 no)⟩,
    ⟨both.2,fun neg yes => conflict (both.1 yes) neg⟩⟩

/-- A reference at the larger supply of names is already an exact
realization of the older reference on its entire domain. -/
theorem coherent {args : Args V s n}
    (base : Tokens.room R N (restrict R ar N D (save (C.both (lock N m s v)) c args)) 0 1 w) :
    Complete N s v w := by
  obtain ⟨M,d,b,F₀,Y,rfl,run,_,path⟩ := base
  have earlier : Realizes R N C M d b F₀ :=
    ⟨run.rel,run.baseCol,run.bank,run.av,
      fun _ hi => run.ledger _ (hi.trans (lt_add_one m)),
      fun _ hi => run.below _ (hi.trans (lt_add_one m)),
      fun _ hi => run.names _ (hi.trans (lt_add_one s)),run.seen.2.1.1⟩
  exact exact_of_lock earlier run.seen.2.1.2 (k := 0) (by rw [zero_add]; exact path)

/-- The reference v comes from an actual trial and its entire signed
diagram can still be realized with arbitrarily much room. -/
def Active (R : V → V → Prop) (ar : ℒₒᵣ-relation R) (N D : V) (C : Condition V m s) (v : V) :=
  Enough D N ∧ Nonempty (Test R ar N D C) ∧ Tokens.room R N (restrict R ar N D C) 0 1 v ∧
    Open R N (restrict R ar N D (C.both (lock N m s v)))

theorem start_active (test : Test R ar N D C) (size : Enough D N)
    (op : Open R N (restrict R ar N D C)) :
    ∃ v, Active R ar N D C v := by
  obtain ⟨v,base,open'⟩ := lock_open test size op
  exact ⟨v,size,⟨test⟩,base,open'⟩

/-- Each step produces a single internal table and another instance of
the very same extension hypothesis. The next request may depend on both
the new table and the new reference. -/
theorem Active.extend (active : Active R ar N D C v)
    (ok : allowedCode N c n) (args : Args V s n) :
    ∃ S w, Table R N (restrict R ar N D (save (C.both (lock N m s v)) c args)) c n S ∧
      Complete N s v w ∧ Active R ar N D (save (C.both (lock N m s v)) c args) w := by
  obtain ⟨size,⟨test⟩,_,op⟩ := active
  have next := save_open op ok args
  obtain ⟨S,read⟩ := table ok next
  obtain ⟨w,stage⟩ := start_active ((test.locked v).saved c args) size next
  exact ⟨S,w,read,coherent stage.2.2.1,stage⟩

/-- The starting history may already have nonstandard length. -/
theorem active_in_model (model : V↓[ℒₒᵣ] ⊧ F) (R : V → V → Prop) (ar : ℒₒᵣ-relation R)
    (N s m : V) (P : V → V) (req : ∀ d, RequestsAt N s m d (P d)) :
    ∃ D v, Active R ar N D (initial s m P req) v := by
  obtain ⟨D,size⟩ := enough N
  refine ⟨D,?_⟩
  exact start_active (historyTest R ar D s m P req) size
    (history_open R ar N D s m P req model size)

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
