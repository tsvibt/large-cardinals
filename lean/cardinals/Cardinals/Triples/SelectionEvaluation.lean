module

public import Cardinals.Triples.SelectionEnvironments
public import Cardinals.Triples.SelectionNegation
public import Cardinals.Triples.SelectionShift
public import Cardinals.Triples.SelectionSubstitution
public import Cardinals.Triples.ProofDescent

/-!
# Using compositional readings on the actual proof codes

No correctness theorem is assumed for a nonstandard list of formulas.
Negation, shift and simultaneous substitution are proved by definable
induction. The two assignment moves below supply the eigenvariable and
term steps of Foundation's one-sided sequent calculus.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Environments
variable {A : Logic L M} (E : Environments A)

theorem move_iff {n e f p : M} (h : E.move n e f) (he : A.ok n e)
    (hf : A.ok n f) (hp : IsSemiformula L n p) :
    A.sat f (shift L p) ↔ A.sat e p :=
  A.shift_iff E.moveDef E.lift E.shifted h he hf hp

theorem one_iff {e f t p : M} (h : E.sub 1 0 ?[t] e f) (he : A.ok 1 e)
    (hf : A.ok 0 f) (ht : IsTerm L t) (hp : IsSemiformula L 1 p) :
    A.sat f (substs1 L t p) ↔ A.sat e p :=
  A.subst_iff E.subDef E.underBinder E.substituted h he hf (by simp [ht]) hp

theorem open_iff {e f x p : M} (he : A.ok 0 e) (hf : A.ok 0 f) (hx : A.name x)
    (move : E.move 0 e f) (sub : E.sub 1 0 ?[qqFvar 0] (A.push x f) f)
    (hp : IsSemiformula L 1 p) : A.sat f (free L p) ↔ A.sat (A.push x e) p := by
  have de : A.ok 1 (A.push x e) := by simpa using A.extend he hx
  have df : A.ok 1 (A.push x f) := by simpa using A.extend hf hx
  have m : E.move 1 (A.push x e) (A.push x f) := by simpa using E.lift move he hf hx
  exact (E.one_iff sub df hf (by simp [IsTerm]) hp.shift).trans (E.move_iff m de df hp)

open scoped Cardinals.Triples.Reflection
variable {B : Logic ℒₛₑₜ M}

/-- A uniform evaluation valid for every proof bound D. -/
def evaluation (E : Environments B) (D : M) : Reflection.Evaluation D where
  ok := B.ok 0
  sat := B.sat
  okDef := by
    have := B.okDef
    apply DefinableRel.comp (P := B.ok) <;> infer_instance
  satDef := B.satDef
  top := fun _ ok _ => B.verum ok
  complement := fun _ ok _ _ hp _ => B.complement ok hp
  conj := by
    intro e he p q _ h a b
    obtain ⟨hp,hq⟩ := IsSemiformula.and.mp h
    exact (B.conj he hp hq).mpr ⟨a,b⟩
  disj := by
    intro e he p q _ h a
    obtain ⟨hp,hq⟩ := IsSemiformula.or.mp h
    exact (B.disj he hp hq).mpr a
  drop := by
    intro e he
    obtain ⟨f,hf,move⟩ := E.drop he
    exact ⟨f,hf,fun _ _ hp _ => (E.move_iff move hf he hp).mpr⟩
  fresh := by
    intro e he p _ h _ bad
    have hp := IsSemiformula.all.mp h
    obtain ⟨x,fail⟩ := not_forall.mp (mt (B.univ he hp).mpr bad)
    obtain ⟨hx,no⟩ := not_imp.mp fail
    obtain ⟨f,hf,move,sub⟩ := E.fresh he hx
    refine ⟨f,hf,fun a => no ((E.open_iff he hf hx move sub ?_).mp a),
      fun _ _ hq _ => (E.move_iff move he hf hq).mp⟩
    simpa using hp
  witness := by
    intro e he p t _ h _ ht _ a
    obtain ⟨x,hx,sub⟩ := E.term he ht
    have hp := IsSemiformula.exs.mp h
    refine (B.ex he hp).mpr ⟨x,hx,(E.one_iff sub ?_ he ht ?_).mp a⟩
    · simpa using B.extend he hx
    · simpa using hp

end Environments
end Cardinals.Triples.Selection
end
