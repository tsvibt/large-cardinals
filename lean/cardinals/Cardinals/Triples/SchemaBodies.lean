module

public import Cardinals.Triples.SchemaClosure

/-!
# The matrices of Separation and Replacement

Use the exact binder ordering and expansion of uniqueness in Foundation.
Every substitution vector below is fixed independently of the input formula.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.Reflection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def vecCode {n k : ℕ} (w : Fin n → SyntacticSemiterm ℒₛₑₜ k) : ℕ :=
  Matrix.vecToNat fun i => Encodable.encode (w i)

private theorem substitute {m k : ℕ} (φ : SetTheorySemiproposition m)
    (w : Fin m → SyntacticSemiterm ℒₛₑₜ k) :
    (⌜φ ⇜ w⌝ : V) = subst ℒₛₑₜ (vecCode w : V) ⌜φ⌝ := by
  rw [vecCode, ← Semiterm.quote_eq_encode']
  exact congrArg Bootstrapping.Semiformula.val (Semiformula.typed_quote_substs w φ)

private theorem imply {m : ℕ} (φ ψ : SetTheorySemiproposition m) :
    (⌜φ 🡒 ψ⌝ : V) = imp ℒₛₑₜ ⌜φ⌝ ⌜ψ⌝ :=
  congrArg Bootstrapping.Semiformula.val (LCWQIsoGödelQuote.imply φ ψ)

private theorem biconditional {m : ℕ} (φ ψ : SetTheorySemiproposition m) :
    (⌜φ 🡘 ψ⌝ : V) = Bootstrapping.iff ℒₛₑₜ ⌜φ⌝ ⌜ψ⌝ :=
  congrArg Bootstrapping.Semiformula.val (LCWQIsoGödelQuote.iff φ ψ)

def mem01 : SetTheorySemiproposition 3 := “#0 ∈ #1”
def mem02 : SetTheorySemiproposition 3 := “#0 ∈ #2”
def mem03 : SetTheorySemiproposition 4 := “#0 ∈ #3”
def eq01 : SetTheorySemiproposition 3 := “#0 = #1”

def oneInThree := vecCode (k := 3) ![#0]
def swap := vecCode (k := 2) ![#1, #0]
def here := vecCode (n := 2) (k := 2) (#0 :> fun i => #(BinderNotation.finSuccItr i 1))
def there := vecCode (n := 2) (k := 3) (#0 :> fun i => #(BinderNotation.finSuccItr i 2))
def twoInFour := vecCode (k := 4) ![#0, #1]

def sepBody (φ : SetTheorySemiproposition 1) : SetTheoryProposition :=
  “∀ x, ∃ y, ∀ z, z ∈ y ↔ z ∈ x ∧ !φ z”

def replBody (φ : SetTheorySemiproposition 2) : SetTheoryProposition :=
  “(∀ x, ∃! y, !φ x y) → ∀ X, ∃ Y, ∀ y, y ∈ Y ↔ ∃ x ∈ X, !φ x y”

def sepCode (t : V) : V :=
  qqAll (qqExs (qqAll (Bootstrapping.iff ℒₛₑₜ ⌜mem01⌝
    (qqAnd ⌜mem02⌝ (subst ℒₛₑₜ ↑oneInThree t)))))

def uniqueCode (t : V) : V :=
  let s := subst ℒₛₑₜ ↑swap t
  qqAll (qqExs (qqAnd (subst ℒₛₑₜ ↑here s)
    (qqAll (imp ℒₛₑₜ (subst ℒₛₑₜ ↑there s) ⌜eq01⌝))))

def replCode (t : V) : V :=
  imp ℒₛₑₜ (uniqueCode t) (qqAll (qqExs (qqAll (Bootstrapping.iff ℒₛₑₜ ⌜mem01⌝
    (qqExs (qqAnd ⌜mem03⌝ (subst ℒₛₑₜ ↑twoInFour t)))))))

theorem sep_quote (φ : SetTheorySemiproposition 1) :
    (⌜sepBody φ⌝ : V) = sepCode (⌜φ⌝ : V) := by
  simp only [sepBody, Semiformula.quote_all, Semiformula.quote_ex, biconditional,
    Semiformula.quote_and, substitute]
  rfl

theorem repl_quote (φ : SetTheorySemiproposition 2) :
    (⌜replBody φ⌝ : V) = replCode (⌜φ⌝ : V) := by
  simp only [replBody, Semiformula.existsUnique, Semiformula.bexsMem, bexs,
    Semiformula.quote_all, Semiformula.quote_ex, imply, biconditional,
    Semiformula.quote_and, substitute]
  rfl

def sepGraph : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “p t. ∃ a b c d e,
    !(substsGraph ℒₛₑₜ) a ↑oneInThree t ∧ !qqAndDef b ↑(Encodable.encode mem02) a ∧
    !(iffGraph ℒₛₑₜ) c ↑(Encodable.encode mem01) b ∧
    !qqAllDef d c ∧ !qqExsDef e d ∧ !qqAllDef p e”

def uniqueGraph : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “p t. ∃ s a b c d e f,
    !(substsGraph ℒₛₑₜ) s ↑swap t ∧ !(substsGraph ℒₛₑₜ) a ↑here s ∧
    !(substsGraph ℒₛₑₜ) b ↑there s ∧ !(impGraph ℒₛₑₜ) c b ↑(Encodable.encode eq01) ∧
    !qqAllDef d c ∧ !qqAndDef e a d ∧ !qqExsDef f e ∧ !qqAllDef p f”

def replGraph : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “p t. ∃ u a b c d e f g,
    !uniqueGraph u t ∧ !(substsGraph ℒₛₑₜ) a ↑twoInFour t ∧
    !qqAndDef b ↑(Encodable.encode mem03) a ∧ !qqExsDef c b ∧
    !(iffGraph ℒₛₑₜ) d ↑(Encodable.encode mem01) c ∧
    !qqAllDef e d ∧ !qqExsDef f e ∧ !qqAllDef g f ∧ !(impGraph ℒₛₑₜ) p u g”

instance sep_defined : 𝚺ᴬ₁-Function₁ (sepCode : V → V) via sepGraph :=
  .mk fun _ => by simp [sepGraph, sepCode, Semiformula.quote_eq_encode]

instance unique_defined : 𝚺ᴬ₁-Function₁ (uniqueCode : V → V) via uniqueGraph :=
  .mk fun _ => by simp [uniqueGraph, uniqueCode, Semiformula.quote_eq_encode]

instance repl_defined : 𝚺ᴬ₁-Function₁ (replCode : V → V) via replGraph :=
  .mk fun _ => by simp [replGraph, replCode, Semiformula.quote_eq_encode]

end Cardinals.Triples.Reflection
end
