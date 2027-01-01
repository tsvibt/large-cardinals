module

public import Cardinals.Triples.ClauseBooleans

/-!
# Read arbitrary atoms and negative atoms on a single common page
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
    {tc : Test R ar N D C} {tasks : V → V → V} {f : V → V}
variable {A : Trial V} {F₀ : Page V} {P : V → Prop}

/-- The variables may be bound or free. The address array is used at
position n + j for the j-th free variable. -/
def addrVal (n I term : V) := zget I (position n term)

def Seen (P : V → Prop) (N s D b : V) (F₀ : Page V) :=
  ∀ x, Tokens.Legal N s x →
    (P x ↔ Tokens.sat N s (Tokens.frame D b F₀.col F₀.names) ⟪x,0⟫) ∧
    (¬P x ↔ Tokens.sat N s (Tokens.frame D b F₀.col F₀.names) ⟪x,1⟫)

theorem Aligned.arguments {J : V} (al : Aligned D n I J q) (size : Enough D N)
    (hr : (ℒₛₑₜ).IsRel k r) (hv : IsSemitermVec ℒₛₑₜ k n v) (small : ⟪k,r,v⟫ ≤ N) :
    argsAt n v q = ⟪zget J (addrVal n I v.[0]),zget J (addrVal n I v.[1])⟫ := by
  have h0 : (0 : V) < k := by rw [(Selection.Names.rels hr).1]; simp
  have h1 : (1 : V) < k := by rw [(Selection.Names.rels hr).1]; simp
  obtain ⟨l,rgt⟩ := size _ _ _ small
  rw [argsAt,al.2 _ (position_lt (hv.nth h0) l),al.2 _ (position_lt (hv.nth h1) rgt)]
  rfl

def rawAtom (A : Trial V) (F₀ : Page V) (r x y : V) :=
  dispatch (firstSigns A) A.other r 0 F₀.col ⟪zget F₀.names x,zget F₀.names y⟫

theorem Seen.atom (seen : Seen P N s D b F₀) {Q : Condition V m s}
    (run : Realizes R N Q A D b F₀) (lo : Below s I)
    (hr : (ℒₛₑₜ).IsRel k r) (hv : IsSemitermVec ℒₛₑₜ k n v)
    (bound : qqRel k r v+n ≤ N) :
    P ⟪qqRel k r v,n,I⟫ ↔ rawAtom A F₀ r (addrVal n I v.[0]) (addrVal n I v.[1]) := by
  have fit : fitsAt N (qqRel k r v) n := ⟨bound,by simp [hr,hv]⟩
  obtain ⟨q,ok,read⟩ := Aligned.make D n lo run.names
  obtain ⟨fitB,high,_⟩ := limits run fit
  have small : ⟪k,r,v⟫ ≤ N :=
    (le_pair_right 0 _).trans ((lt_add_one _).le.trans (le_self_add.trans bound))
  have law := (run.bank.1.2.2.2.2.2.1 n k r v hr hv).1 fitB F₀.col q
    (run.av.edge.target.truncate high.le) ok.1
  rw [read.arguments run.bank.1.1 hr hv small] at law
  have ans := (seen _ (fit.legal lo)).1.trans (on_tuple fit lo read b F₀.col 0)
  rw [show slot (0 : V) = 11 by simp [slot]] at ans
  exact ans.trans law.1

theorem Seen.negAtom (seen : Seen P N s D b F₀) {Q : Condition V m s}
    (run : Realizes R N Q A D b F₀) (lo : Below s I)
    (hr : (ℒₛₑₜ).IsRel k r) (hv : IsSemitermVec ℒₛₑₜ k n v)
    (bound : qqNRel k r v+n ≤ N) :
    ¬P ⟪qqNRel k r v,n,I⟫ ↔ rawAtom A F₀ r (addrVal n I v.[0]) (addrVal n I v.[1]) := by
  have fit : fitsAt N (qqNRel k r v) n := ⟨bound,by simp [hr,hv]⟩
  obtain ⟨q,ok,read⟩ := Aligned.make D n lo run.names
  obtain ⟨fitB,high,_⟩ := limits run fit
  have small : ⟪k,r,v⟫ ≤ N :=
    (le_pair_right 1 _).trans ((lt_add_one _).le.trans (le_self_add.trans bound))
  have law := (run.bank.1.2.2.2.2.2.1 n k r v hr hv).2 fitB F₀.col q
    (run.av.edge.target.truncate high.le) ok.1
  rw [read.arguments run.bank.1.1 hr hv small] at law
  have ans := (seen _ (fit.legal lo)).2.trans (on_tuple fit lo read b F₀.col 1)
  rw [show slot (1 : V) = 12 by simp [slot]] at ans
  exact ans.trans law.2

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
