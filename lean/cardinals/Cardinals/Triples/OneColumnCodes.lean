module

public import Cardinals.Triples.Statements

/-!
# One list and repeated copies

S is the same list of n+1 representatives at every step. The second
array B stores the successive bounds. Both the main row and the row
matching each prefix are quantified over the carrier, never over words.
The check for a prefix ending at index i uses j = i+1 in the question.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.OneColumn
open Code IsMapping
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def starts (g e S x : V) := ties false g e x (zget S 0)

def startsDef : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “g e s x. ∃ a <⁺ s, !zgetDef a s 0 ∧ !(tiesDef false) g e x a”

instance starts_defined : 𝚺ᴬ₀.Defined (V := V)
    (fun v ↦ starts (v 0) (v 1) (v 2) (v 3)) startsDef :=
  .mk fun v ↦ by simp [startsDef,starts,get_le]

def matchAt (g e S x y i : V) :=
  ties false g e (op g y (zget S i)) (op g x (zget S i))

def matchDef : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “g e s x y i. ∃ a <⁺ s, !zgetDef a s i ∧ ∃ b <⁺ g, !opDef b g y a ∧
      ∃ c <⁺ g, !opDef c g x a ∧ !(tiesDef false) g e b c”

instance match_defined : 𝚺ᴬ₀.Defined (V := V)
    (fun v ↦ matchAt (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) matchDef :=
  .mk fun v ↦ by simp [matchDef,matchAt,get_le,op_le]

def reach (g e S x y i : V) :=
  cmp false g e (op g y (op g x (zget S i))) (op g x (zget S (i+1)))

def reachDef : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “g e s x y i. ∃ a <⁺ s, !zgetDef a s i ∧ ∃ b <⁺ s, !zgetDef b s (i + 1) ∧
    ∃ c <⁺ g, !opDef c g x a ∧ ∃ d <⁺ g, !opDef d g y c ∧
    ∃ f <⁺ g, !opDef f g x b ∧ !(cmpDef false) g e d f”

instance reach_defined : 𝚺ᴬ₀.Defined (V := V)
    (fun v ↦ reach (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) reachDef :=
  .mk fun v ↦ by simp [reachDef,reach,get_le,op_le]

/-- Single-row prefix witnesses through the first n positions. -/
def good (g e s S x n : V) :=
  ∀ i < n, ∃ y ∈ s, starts g e S y ∧
    (∀ k ≤ i, matchAt g e S x y k) ∧ reach g e S x y i

def goodDef : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “g e c s x n. ∀ i < n, ∃ y ∈' c, !startsDef g e s y ∧
    (∀ k <⁺ i, !matchDef g e s x y k) ∧ !reachDef g e s x y i”

instance good_defined : 𝚺ᴬ₀.Defined (V := V)
    (fun v ↦ good (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) goodDef :=
  .mk fun v ↦ by simp [goodDef,good]

def move (g e s S n x b : V) :=
  starts g e S x ∧ ¬cmp false g e (op g x (zget S 0)) b ∧
    ¬cmp false g e e (op g x (op g x b)) ∧ good g e s S x n

def moveDef : 𝚺ᴬ₀.Semisentence 7 := .mkSigma
  “g e c s n x b. !startsDef g e s x ∧
    (∃ a <⁺ s, !zgetDef a s 0 ∧ ∃ d <⁺ g, !opDef d g x a ∧ ¬!(cmpDef false) g e d b) ∧
    (∃ a <⁺ g, !opDef a g x b ∧ ∃ d <⁺ g, !opDef d g x a ∧ ¬!(cmpDef false) g e e d) ∧
    !goodDef g e c s x n”

instance move_defined : 𝚺ᴬ₀.Defined (V := V)
    (fun v ↦ move (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) moveDef :=
  .mk fun v ↦ by simp [moveDef,move,get_le,op_le]

/-- A partial play of length l on the full list. -/
def play (g e s S n B l : V) :=
  zget B 0 = zget S n ∧ ∀ i < l, ∃ x ∈ s, move g e s S n x (zget B i) ∧
    zget B (i+1) = op g x (op g x (zget B i))

def playDef : 𝚺ᴬ₀.Semisentence 7 := .mkSigma
  “g e c s n b l.
    (∃ a <⁺ b, !zgetDef a s n ∧ !zgetDef a b 0) ∧
    ∀ i < l, ∃ x ∈' c, ∃ a <⁺ b, !zgetDef a b i ∧ !moveDef g e c s n x a ∧
      ∃ d <⁺ g, !opDef d g x a ∧ ∃ f <⁺ b, !opDef f g x d ∧ !zgetDef f b (i + 1)”

instance play_defined : 𝚺ᴬ₀.Defined (V := V)
    (fun v ↦ play (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) playDef :=
  .mk fun v ↦ by
    simp [playDef,play,get_le,op_le]

def certificate (g e s S n B : V) :=
  Valid false g e s ∧ Marks false g e s S (n+1) ∧ play g e s S n B n

def certificateDef : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “g e c s n b. !(validDef false) g e c ∧ !(marksDef false) g e c s (n + 1) ∧
    !playDef g e c s n b n”

instance certificate_defined : 𝚺ᴬ₀.Defined (V := V)
    (fun v ↦ certificate (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) certificateDef :=
  .mk fun v ↦ by simp [certificateDef,certificate]

/-- Only positive requests need a certificate. -/
def check (n w : V) := n = 0 ∨ ∃ g < w, ∃ e < w, ∃ s < w, ∃ S < w, ∃ B < w,
  certificate g e s S n B

def checkDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “w n. n = 0 ∨ ∃ g < w, ∃ e < w, ∃ c < w, ∃ s < w, ∃ b < w,
    !certificateDef g e c s n b”

instance check_defined : 𝚺ᴬ₀.Defined (V := V) (fun v ↦ check (v 1) (v 0)) checkDef :=
  .mk fun v ↦ by simp [checkDef,check]

theorem primitive : PrimrecRel (check : ℕ → ℕ → Prop) := by
  have h := delta0_primrec Empty.elim checkDef.sigmaZero
  let a : ℕ × ℕ → List.Vector ℕ 2 := fun p => p.2 ::ᵥ p.1 ::ᵥ List.Vector.nil
  have ha : Primrec a := by unfold a; primrec
  apply PrimrecRel.mk
  apply (h.comp ha).of_eq
  intro p
  simp [a,List.Vector.cons_get]

def problem : Problem := ⟨check,primitive⟩

def presentation : Presentation problem where
  matrix := checkDef.val
  bounded := checkDef.sigmaZero.of_zero
  correct n := by simp [problem]

def C := presentation.sentence

theorem sentence_iff : (V↓[ℒₒᵣ] ⊧ C) ↔ ∀ n : V, ∃ w, check n w := by
  simp [C,Presentation.sentence,presentation]

end Cardinals.Triples.OneColumn
end
