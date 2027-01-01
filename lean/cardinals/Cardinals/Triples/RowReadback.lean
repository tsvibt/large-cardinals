module

public import Cardinals.Triples.RowKernel

/-!
# Readback from supported arithmetic tests

No bound on the value of a chosen witness in the interpreted ω is
postulated. Use PA induction to fix the input numeral in a trial.
Read an actual witness from the same trial. The only truth test to
transport is a fixed bounded formula with two arguments. On the set
side, Zermelo set theory suffices throughout.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

namespace Names.Presents
variable {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] (s : D.Presents R V) (a : D.Reads A R)
    [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

open Cardinals.Omega
open scoped Cardinals.Triples.Internal
local notation "N" => translation.Model V

/-- The decoder may assign different numerical values to the same
bottom name in different trials. Only the graph laws below are needed. -/
structure BottomTests (s : D.Presents R V) (P : Plan M) (u : M) where
  bot : M → Prop
  botDef : ℒₒᵣ-predicate bot
  cover : ∀ y : N, ∃ x, bot x ∧ s.view x = y.val
  value : M → M → M
  valueDef : ℒₒᵣ-function₂ value
  zero : ∀ x, bot x → s.view x = 0 → P.ReadsAs u value 0 x
  step : ∀ x y, bot x → bot y → s.view x ∈ (ω : V) →
    s.view y = SetTheory.succ (s.view x) →
    P.Supports u (fun w => value w y = value w x + 1)

namespace BottomTests
variable {s} {P : Plan M} {u : M} (d : s.BottomTests P u)

/-- The two assignments use the same fixed formula code. Their
numerical inputs can differ. -/
def Checks (d : s.BottomTests P u) (φ : Reflection.Predicate) :=
  ∀ (x y : N) (i j : M), d.bot i → d.bot j → s.view i = x.val → s.view j = y.val →
    Verification.accepts φ x y →
    P.Supports u (fun w => Verification.accepts φ (d.value w i) (d.value w j))

include d a

/-- Induction takes place on the definable existence of a sufficient
guard, not on the external order of a nonstandard trial. -/
theorem numeral (n : M) : ∀ x, d.bot x → Denotes A n x → P.ReadsAs u d.value n x := by
  have := d.botDef
  have := denotes_def A
  have := P.readsAs_def u d.valueDef
  refine Descent.induction
    (P := fun k => ∀ x, d.bot x → Denotes A k x → P.ReadsAs u d.value k x)
    ?_ ?_ ?_ n
  · apply Definable.all
    apply Definable.imp
    · apply DefinablePred.comp (P := d.bot)
      infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := Denotes A) <;> infer_instance
    apply DefinableRel.comp (P := P.ReadsAs u d.value) <;> infer_instance
  · intro x hx t
    exact d.zero x hx ((s.denotes_zero a x).mp t)
  intro k ih y hy t
  obtain ⟨x,hx,e⟩ := d.cover (s.image a k)
  change s.view x = s.number a k at e
  have old : P.Supports u (fun w => d.value w x = k) :=
    ih x hx ((s.denotes_iff a k x).mpr e)
  have fresh := d.step x y hx hy (by rw [e]; exact s.number_mem a k)
    (by rw [e,← s.number_succ]; exact (s.denotes_iff a _ _).mp t)
  exact (old.and fresh).imp fun _ p => p.2.trans (congrArg (· + 1) p.1)

/-- A single externally bounded formula suffices for each fixed
Σ₁ predicate. The parameter n itself may be nonstandard. -/
theorem downward (hs : P.Open u) {φ : Reflection.Predicate} (check : d.Checks φ)
    (n : M) (hit : Holds φ (s.image a n)) : Holds φ n := by
  obtain ⟨y,b⟩ := (Verification.holds_iff φ _).mp hit
  obtain ⟨i,hi,ei⟩ := d.cover (s.image a n)
  obtain ⟨j,hj,ej⟩ := d.cover y
  have num : P.Supports u (fun w => d.value w i = n) :=
    d.numeral a n i hi ((s.denotes_iff a n i).mpr ei)
  have atom := check _ _ i j hi hj ei ej b
  obtain ⟨w,eq,t⟩ := (num.and atom).realize hs
  exact (Verification.holds_iff φ n).mpr ⟨d.value w j,eq ▸ t⟩

theorem readback (hs : P.Open u) (check : d.Checks syntaxTests.partialTrue)
    (x : M) (hit : ∃ y, Witness (s.image a x) y) : Holds syntaxTests.partialTrue x :=
  d.downward a hs check x ((witness_iff _).mpr hit)

theorem bound (hs : P.Open u) (check : d.Checks syntaxTests.partialTrue)
    (x : M) (hit : ∃ y, Witness (s.image a x) y) :
    ∃ b : M, ∃ y ≤ s.image a b, Witness (s.image a x) y :=
  (s.bounded_readback a x).mp (d.readback a hs check x hit)

end BottomTests
end Names.Presents

end Cardinals.Triples.Selection
end
