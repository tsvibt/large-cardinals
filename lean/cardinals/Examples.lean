module

import Cardinals
meta import Cardinals.Triples.Small
meta import Cardinals.Triples.Checker

/-! Small end-to-end tests. None postulate the existence of a large cardinal. -/

open Cardinals FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic

namespace Examples

def bigger : Problem := ⟨fun n w => n < w, Primrec.nat_lt⟩

def presentation : Presentation bigger where
  matrix := “w n. n < w”
  bounded := by simp
  correct := by intro n; simp [bigger]

theorem inPA : 𝗣𝗔 ⊢ presentation.sentence := by
  apply Arithmetic.complete.{0}
  intro M _ _
  simp [Presentation.sentence, presentation]
  exact fun n => ⟨n+1, by simp⟩

theorem inZFC : 𝗭𝗙𝗖 ⊢ Omega.translation.translate presentation.sentence :=
  Omega.transfer inPA

example : bigger.Total := Omega.total_of_zfc presentation inZFC
example : bigger.Total := Upper.total (p := presentation) inZFC (Set.Subset.refl _) Omega.zfc_reflects
example : 𝗣𝗔 ⊢ presentation.instanceAt 42 := presentation.specialize inPA 42

-- Reversing the inequality makes the zero instance impossible.
def smaller : Problem := ⟨fun n w => w < n, Primrec.nat_lt.swap⟩

def reversed : Presentation smaller where
  matrix := “w n. w < n”
  bounded := by simp
  correct := by intro n; simp [smaller]

example : ¬ (𝗭𝗙𝗖 ⊢ Omega.translation.translate reversed.sentence) := by
  intro d
  obtain ⟨w, hw⟩ := Omega.total_of_zfc reversed d 0
  exact Nat.not_lt_zero w hw

-- At the end of the first block the opponent chooses a second length.
example (α : Type*) [LinearOrder α] (S : Set α) :
    Positive (Ordinal.omega0 * 2 : Ordinal.{0}) S ↔
    ∀ n, Rounds (fun T => ∀ m, Rounds IsStationary m T) n S := by
  have e := congrFun (blocks_eq.{0} (α := α) 2) S
  simpa [Blocks] using (iff_of_eq e).symm

example {κ θ : Ordinal} (e : RankMap κ θ) (r : ℕ) :
    Blocks r (Set.univ : Set (Set.Iio κ)) := by
  rw [blocks_eq]
  exact e.positive _

end Examples

-- Exercise the raw executable checker on the same input arrays as the
-- proofs in Small. The correctness proofs do not rely on this evaluation.
open Cardinals.Triples Cardinals.Triples.Small in
#guard Checker.check ⟨0, mul, marks⟩ true

open Cardinals.Triples Cardinals.Triples.Small in
#guard Checker.check (sample marks) false

open Cardinals.Triples Cardinals.Triples.Small in
#guard !Checker.check (sample alt) false
