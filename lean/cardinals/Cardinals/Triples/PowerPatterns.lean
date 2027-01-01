module

public import Cardinals.Triples.PowerSyntaxBind

/-!
# Membership tests and bisimilarity defined using families of subrows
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


theorem cut1 {Q : (V → V → Prop) → V → V → Prop}
    (g : Written (fun E (ρ : Option V → V) => Q E (ρ (some 0)) (ρ none))) :
    AvailableCuts (fun E => ∀ x, Cuts E (Q E x)) := by
  obtain ⟨k,p⟩ := g.cut
  refine ⟨k,fun N M P hk nm sat sep x => ?_⟩
  simpa only [Option.elim,hd_addr] using p N M P hk nm sat sep (prepend x 0)

theorem cut2 {Q : (V → V → Prop) → V → V → V → Prop}
    (g : Written (fun E (ρ : Option V → V) => Q E (ρ (some 0)) (ρ (some 1)) (ρ none))) :
    AvailableCuts (fun E => ∀ x y, Cuts E (Q E x y)) := by
  obtain ⟨k,p⟩ := g.cut
  refine ⟨k,fun N M P hk nm sat sep x y => ?_⟩
  simpa only [Option.elim,hd_addr,addr1] using p N M P hk nm sat sep (prepend x (prepend y 0))

theorem cut3 {Q : (V → V → Prop) → V → V → V → V → Prop}
    (g : Written (fun E (ρ : Option V → V) => Q E (ρ (some 0)) (ρ (some 1)) (ρ (some 2)) (ρ none))) :
    AvailableCuts (fun E => ∀ x y z, Cuts E (Q E x y z)) := by
  obtain ⟨k,p⟩ := g.cut
  refine ⟨k,fun N M P hk nm sat sep x y z => ?_⟩
  simpa only [Option.elim,hd_addr,addr1,addr2] using p N M P hk nm sat sep (prepend x (prepend y (prepend z 0)))

namespace Profile

variable {α : Type*}

def Agree (E : α → α → Prop) (r x y : α) :=
  ∀ t, E t r → (E x t ↔ E y t)

def Region (E : α → α → Prop) (b : α) := ∀ x y, E x b → E y x → E y b

def Match (E H : α → α → Prop) (x y : α) :=
  (∀ i, E i x → ∃ j, E j y ∧ H i j) ∧ (∀ j, E j y → ∃ i, E i x ∧ H i j)

def Stable (E : α → α → Prop) (b r : α) :=
  ∀ x y, E x b → E y b → Agree E r x y → Match E (Agree E r) x y

/-- A family of tests on a transitive region which matches predecessors. -/
def Related (E : α → α → Prop) (x y : α) :=
  ∃ b r, Region E b ∧ E x b ∧ E y b ∧ Stable E b r ∧ Agree E r x y

def Diamond (E : α → α → Prop) (r i x : α) :=
  ∃ j, E j x ∧ Agree E r i j

def Invariant (E H : α → α → Prop) (b t : α) :=
  ∀ x y, E x b → E y b → H x y → (E x t ↔ E y t)

def Good (E : α → α → Prop) (x : α) :=
  ∀ t, E x t → ∃ j, E j t ∧ ∀ i, E i j → ¬E i t

def Member (E : α → α → Prop) (x y : α) := ∃ j, E j y ∧ Related E x j

end Profile

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
