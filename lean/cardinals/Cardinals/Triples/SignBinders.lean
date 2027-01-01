module

public import Cardinals.Triples.SignRules

/-!
# Quantification over the image domain

The second slot is an arbitrary internally coded tuple. An actual
witness at the source can be extended, while a witness obtained by
compressing a failed command can be new at the image. We never pull
that witness back to a preimage.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.Signs
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s B H h i r m k T W a : V} {t : Valid q g e s}
    {L K : Slots t (point t B H)} {D X : RankTest L h}
    {A C : Signs L r} {P : RankTest L r} {N : RankTest L (r+1)}

open OnePair

/-- Denying a bound instance and denying current existence at all
legal images give literally the same test. -/
theorem bind_eq (R : RankTest (L.prod K) r) :
    (Premises.bind R).command = (someArg R).K := by
  have ext {J I : RankTest L (r+1)} (eq : ∀ U u, J.holds U u ↔ I.holds U u) :
      J = I := by
    have e : J.holds = I.holds := funext fun U => funext fun u => propext (eq U u)
    cases J
    cases I
    cases e
    rfl
  apply ext
  intro U u
  constructor
  · rintro no ⟨f,Y,_,col,sent,z,hz,hit⟩
    exact no ⟨f,Y,z,col,sent,hz,hit⟩
  rintro no ⟨f,Y,z,col,sent,hz,hit⟩
  exact no ⟨f,Y,0,col,sent,z,hz,hit⟩

/-- Project both sides of the calculation through the same binder.
The retained test R only sees the old tuple. -/
theorem Cross.project {F : RankTest (L.prod K) r} {G : RankTest (L.prod K) (r+1)}
    (c : Cross (D.left K) F G m k) : Cross D (someArg F) (someArg G) m k := by
  constructor
  · intro U Y u av path hu old hit
    obtain ⟨z,hz,sat⟩ := hit
    have valid := (L.prod_valid K _ _ _).mpr ⟨hu,hz⟩
    have saved : (D.left K).holds U ⟪u,z⟫ := by
      simpa only [RankTest.left,pi₁_pair] using old
    have yes := c.advance av path valid saved sat
    rw [L.prod_extend] at yes
    have le := t.table.le_of_lt (path.edge.sep zero_le zero_le)
    exact ⟨_,K.extend_valid hz le path.target.start,yes⟩
  intro R no
  have init : Stops ((D.left K).both (R.left K)) F 0 := by
    intro U Y u av path hu held hit
    refine no (a := π₁ u) av path hu.1 ⟨held.1,held.2⟩ ⟨π₂ u,hu.2,?_⟩
    rwa [pair_unpair]
  intro U Y u av path hu held hit
  obtain ⟨z,hz,sat⟩ := hit
  refine c.exchange _ init av path ((L.prod_valid K _ _ _).mpr ⟨hu,hz⟩) ?_ sat
  exact ⟨by simpa only [RankTest.left,pi₁_pair] using held.1,
    by simpa only [RankTest.left,pi₁_pair] using held.2⟩

theorem Safe.existential {F : Signs (L.prod K) r} {G : RankTest (L.prod K) r}
    (base : Column t H B) (high : r+1+1 < h)
    (p : Safe ((D.left K).both (G.raise ((lt_add_one r).le.trans
      ((lt_add_one (r+1)).le.trans high.le)))) F m) :
    Safe D (F.existential G) (unary m) := by
  have rh := (lt_add_one r).trans ((lt_add_one (r+1)).trans high)
  unfold Signs.existential
  rw [bind_eq,bind_eq]
  apply (Cross.guarded base rh p).project.safe base high
  rw [zero_add,add_comm m]

end Cardinals.Triples.Code.Internal.Signs
end
