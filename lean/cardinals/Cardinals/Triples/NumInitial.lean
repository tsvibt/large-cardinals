module

public import Cardinals.Triples.NumIterate

/-!
# The source numerals form an initial segment of the quotient's omega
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

namespace Profile.Bottom

variable {P : V → Prop} {M : V} {S : V → V → V → Prop}
open FFL.FirstOrder.SetTheory Cardinals.Triples.Reflection
variable (A : ArithmeticModel N s a P S)
open Cardinals.Omega
open scoped Cardinals.Triples.Internal
variable [A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭]

namespace ArithmeticModel

def number (i : V) := A.system.world.obj (address P i) (A.marked i).2

theorem number_mem (i : V) : A.number i ∈ (ω : A.system.world.Sets) := by
  rw [← A.system.omega_eq,A.system.represented]
  exact ⟨_,A.located i,rfl⟩

omit [A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem number_agrees (h : i ≤ s) : A.number i = A.value i h := by
  unfold number value
  apply A.system.world.obj_eq.mpr
  rw [A.agreed h]
  exact A.system.world.refl _

theorem number_zero : A.number 0 = 0 := by
  rw [A.number_agrees zero_le,zero_def]
  exact isEmpty_iff_eq_empty.mp A.system.is_zero

theorem number_succ (i : V) : A.number (i+1) = SetTheory.succ (A.number i) :=
  (A.system.world.extensionality _ _).mpr fun u =>
    (A.system.is_succ (A.located i) (A.located (i+1)) (A.link i) u).trans mem_succ_iff.symm

omit [A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭] in
include A in
theorem wide (n j : V) : ∃ r, j < r ∧ ∀ i ≤ n, address P i < r := by
  obtain ⟨c,hc⟩ := history_exists A.advance_def 0 n
  refine ⟨j+1+(c+1),(lt_add_one _).trans_le le_self_add,fun i hi => ?_⟩
  rw [address,hc.at_run A.advance_def hi]
  exact ((get_le c i).trans_lt (lt_add_one c)).trans_le le_add_self

omit [A.system.world.Sets↓[ℒₛₑₜ] ⊧* 𝗭] in
include A in
theorem track {T : Trial V} {G : Page V} (sm : Sample P s r h l T G)
    (room : ∀ i ≤ n, address P i < r) (small : i ≤ n) : amount G (address P i) = i := by
  have := A.address_def
  refine Descent.induction (P := fun j => j ≤ n → amount G (address P j) = j)
    (by unfold amount; definability) ?_ ?_ i small
  · intro _
    rw [A.first,sm.fixed 0 zero_le]
  intro j ih hj
  have lo := (lt_add_one j).le.trans hj
  have t := (sm.compare (room _ hj) (room _ lo) (A.marked _).1 (A.marked _).1).1.mp (A.link j)
  rw [t,ih lo]

theorem number_lt (i j : V) : A.number i ∈ A.number j ↔ i < j := by
  obtain ⟨r,_,b⟩ := A.wide (i+j) 0
  obtain ⟨T,G,sm⟩ := A.sample r 0 0
  have bi : i ≤ i+j := le_self_add
  have bj : j ≤ i+j := le_add_self
  have t := (A.comparison sm (b i bi) (b j bj) (A.marked i).1 (A.marked j).1
    (A.marked i).2 (A.marked j).2).2
  rw [A.track sm b bi,A.track sm b bj] at t
  exact t

theorem members (x : A.system.world.Sets) (n : V) :
    x ∈ A.number n ↔ ∃ i < n, x = A.number i := by
  constructor
  · intro hx
    have mem : x ∈ (ω : A.system.world.Sets) :=
      IsTransitive.ω.transitive _ (A.number_mem n) _ hx
    obtain ⟨j,hj,nj,rfl⟩ := (A.system.omega_iff x).mp mem
    obtain ⟨r,jr,b⟩ := A.wide n j
    obtain ⟨T,G,sm⟩ := A.sample r 0 0
    have t := (A.comparison sm jr (b n le_rfl) nj (A.marked n).1 hj (A.marked n).2).2.mp hx
    rw [A.track sm b le_rfl] at t
    refine ⟨_,t,(A.comparison sm jr (b _ t.le) nj (A.marked _).1 hj (A.marked _).2).1.mpr ?_⟩
    exact (A.track sm b t.le).symm
  rintro ⟨i,hi,rfl⟩
  exact (A.number_lt i n).mpr hi

end ArithmeticModel

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
