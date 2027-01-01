module

public import Cardinals.Triples.PowerSyntax

/-!
# Binders and separation for fixed formulas with arbitrary parameters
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
variable {α : Type*} {Q : (V → V → Prop) → (α → V) → V → Prop}

theorem Written.univ (l : Written (fun E (ρ : Option α → V) =>
      Q E (fun i => ρ (some i)) (ρ none))) : Written (fun E ρ => ∀ t, Q E ρ t) := by
  intro n f
  let g : Option α → V := fun i => i.elim 0 (fun j => f j+1)
  obtain ⟨u,b,hu,_,p⟩ := l (n+1) g
  have sf : IsSemiformula ℒₛₑₜ n (qqAll u) := by simpa using hu
  refine ⟨_,qqAll u+n+b,sf,le_self_add.trans le_self_add,?_⟩
  intro M P h sat I
  refine (sat.quantifiers.all _ _ _ (le_self_add.trans h) hu).trans (forall_congr' fun t => ?_)
  have eq := p M P (le_add_self.trans h) sat (prepend t I)
  simpa only [g,Option.elim,hd_addr,tl_addr] using eq

theorem Written.someVar (l : Written (fun E (ρ : Option α → V) =>
      Q E (fun i => ρ (some i)) (ρ none))) : Written (fun E ρ => ∃ t, Q E ρ t) := by
  intro n f
  let g : Option α → V := fun i => i.elim 0 (fun j => f j+1)
  obtain ⟨u,b,hu,_,p⟩ := l (n+1) g
  have sf : IsSemiformula ℒₛₑₜ n (qqExs u) := by simpa using hu
  refine ⟨_,qqExs u+n+b,sf,le_self_add.trans le_self_add,?_⟩
  intro M P h sat I
  refine (sat.quantifiers.exs _ _ _ (le_self_add.trans h) hu).trans (exists_congr fun t => ?_)
  have eq := p M P (le_add_self.trans h) sat (prepend t I)
  simpa only [g,Option.elim,hd_addr,tl_addr] using eq

def Cuts (E : V → V → Prop) (Q : V → Prop) :=
  ∀ b, ∃ y, ∀ j, E j y ↔ E j b ∧ Q j

def EventuallyCuts (Q : (V → V → Prop) → V → V → Prop) :=
  ∃ k : V, ∀ N M (P : V → Prop), k ≤ N → N ≤ M → Compositional M P → Separation N P →
    ∀ I, Cuts (interp P 1) (Q (interp P 1) I)

theorem Written.cut {G : (V → V → Prop) → (Option V → V) → Prop}
    (g : Written G) : EventuallyCuts (fun E I j => G E (fun i => i.elim j (zget I))) := by
  let f : Option V → V := fun i => i.elim 0 (fun t => t+1)
  obtain ⟨c,k,sf,ck,p⟩ := g 1 f
  refine ⟨k,fun N M P hk nm sat sep I b => ?_⟩
  obtain ⟨y,_,hy⟩ := sep c (ck.trans hk) sf b I 0
  refine ⟨y,fun j => (hy j).trans (and_congr Iff.rfl ?_)⟩
  have eq : (fun i => zget (prepend j I) (f i)) = (fun i : Option V => i.elim j (zget I)) := by
    funext i
    cases i with
    | none => exact hd_addr _ _
    | some t => exact tl_addr _ _ _
  exact (p M P (hk.trans nm) sat _).trans (by rw [eq])

/-- Finite lists of concrete separation requests can be combined by increasing
the initial budget. The cutoff is chosen independently of all parameters. -/
def AvailableCuts (G : (V → V → Prop) → Prop) :=
  ∃ k : V, ∀ N M (P : V → Prop), k ≤ N → N ≤ M → Compositional M P → Separation N P →
    G (interp P 1)

theorem AvailableCuts.and {G H : (V → V → Prop) → Prop}
    (g : AvailableCuts G) (h : AvailableCuts H) : AvailableCuts (fun E => G E ∧ H E) := by
  obtain ⟨b,p⟩ := g
  obtain ⟨d,q⟩ := h
  exact ⟨b+d,fun N M P a nm s t => ⟨p N M P (le_self_add.trans a) nm s t,
    q N M P (le_add_self.trans a) nm s t⟩⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
