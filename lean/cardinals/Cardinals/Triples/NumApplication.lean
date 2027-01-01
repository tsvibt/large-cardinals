module

public import Cardinals.Triples.NumDenotes

/-!
# Read the application of any fixed set formula at a nonstandard input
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

namespace ArithmeticModel

theorem applies (φ : SetTheorySemisentence 1) (small : n ≤ s)
    (bd : application φ n+0 ≤ N) (I : V) :
    S (application φ n) 0 I ↔ (A.system.world.Sets ⊧/![A.value n small] φ) := by
  rw [application,Reflection.wrap] at bd ⊢
  have f := (numCode_closed n).isSemiformula
  have g : IsSemiformula ℒₛₑₜ (1 : V) ⌜φ⌝ := by
    simp
  have b : qqAnd (numCode n) ⌜φ⌝+(0+1) ≤ N := bindBudget bd (by simp)
  have form : IsSemiformula ℒₛₑₜ (0+1 : V) (qqAnd (numCode n) ⌜φ⌝) := by simp [f,g]
  rw [A.model.truth.exs _ _ _ bd form,zero_add]
  rw [zero_add] at b
  have test (x : V) (hx : Good (interp P 1) x) :
      S (qqAnd (numCode n) ⌜φ⌝) 1 (prepend x I) ↔
      A.system.world.obj x hx = A.value n small ∧
      (A.system.world.Sets ⊧/![A.system.world.obj x hx] φ) := by
    have t := A.model.truth.standard φ (A.one hx I)
      (by rw [Nat.cast_one]; exact subBudget b (by simp))
    rw [Nat.cast_one] at t
    rw [A.model.truth.conj _ _ _ _ b f g,A.denotes small (subBudget b (by simp)) hx,t]
    exact and_congr A.system.world.obj_eq.symm Iff.rfl
  constructor
  · rintro ⟨x,hx,hit⟩
    obtain ⟨eq,h⟩ := (test x hx).mp hit
    rwa [eq] at h
  exact fun h => ⟨n,A.usable small,(test n (A.usable small)).mpr ⟨rfl,h⟩⟩

end ArithmeticModel

/-- The same numerical quotient reads every bounded proof of the
application of a fixed formula to the requested internal numeral. -/
theorem fixed_application (f : V↓[ℒₒᵣ] ⊧ F) (φ : SetTheorySemisentence 1)
    (pr : Proof 𝗭 D (application φ n)) (small : n ≤ s) (k : V) :
    ∃ N ≥ k, ∃ a, ∃ P : V → Prop, ∃ S : V → V → V → Prop,
      ∃ A : ArithmeticModel N s a P S,
        (∀ ψ ∈ 𝗭, (⌜ψ⌝ : V) ≤ k → A.system.world.Sets↓[ℒₛₑₜ] ⊧ ψ) ∧
        (A.system.world.Sets ⊧/![A.value n small] φ) := by
  obtain ⟨N,b,a,P,S,A,ax,sound⟩ := arithmetic_sound f D (k+application φ n) s
  have h := (lt_add_one _).le.trans b
  have bd : application φ n+0 ≤ N := by rw [add_zero]; exact le_add_self.trans h
  exact ⟨N,le_self_add.trans h,a,P,S,A,fun ψ hψ hb => ax ψ hψ (hb.trans le_self_add),
    (A.applies φ small bd 0).mp (sound D le_rfl _ pr 0 A.model.admits_zero)⟩

end Profile.Bottom

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
