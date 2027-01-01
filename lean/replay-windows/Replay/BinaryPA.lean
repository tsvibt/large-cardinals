module
public import Replay.TermModel
public import Replay.GroundSound
public import Replay.Reify

@[expose] public section

/-! A finite proof system for arithmetic with binary operations.
The arithmetic laws form one explicit antecedent. Logical clauses and
the induction schema supply the ground proof rules. Free indices outside
the quantifiers are interpreted at zero. -/
set_option autoImplicit false
namespace Replay.Host.Arith
open Ground

/-- A finite list of ground instances and a closed propositional tableau. -/
def Derivable (p : Fm Empty) := Proves Rule (sat (.imp base p) [])

theorem Derivable.sound {p : Fm Empty} (hp : Derivable p)
    {X : Type} [LinearOrder X] {R : Probe X} (B : Binary R) (h : R.Laws) (ind : Scheme B) :
    Fm.eval B Empty.elim (fun _ => R.ops.base) p := by
  have e : Fm.eval B Empty.elim (env B R.ops.base []) base →
      Fm.eval B Empty.elim (env B R.ops.base []) p :=
    Proves.sound hp _ (valid_valuation B R.ops.base ind)
  have hz : env B R.ops.base [] = fun _ => R.ops.base := by
    funext i
    simp [env]
  rw [hz] at e
  exact e ((Fm.raw_eval B _ base).mp ((raw_base R B.key _).mpr ⟨h,B,rfl⟩))

/-- A missing proof gives a genuine countable countermodel,
including the whole parameterized first-order induction schema. -/
theorem countermodel {p : Fm Empty} (hn : ¬Derivable p) :
    ∃ (X : Type) (_ : LinearOrder X) (_ : Countable X) (R : Probe X) (B : Binary R),
      R.Laws ∧ Scheme B ∧ ¬ Fm.eval B Empty.elim (fun _ => R.ops.base) p := by
  by_contra bad
  apply hn
  apply finite_proof
  intro v hv
  have h : Valid v := hv
  change v (.sat (.imp base p) [])
  rw [h.truth,Fm.raw]
  intro hb
  obtain ⟨laws,B,he⟩ := (raw_base _ _ _).mp hb
  rw [← he,Fm.raw_eval]
  have hz : h.stack [] = fun _ => h.host.ops.base := by
    funext i
    simp [Valid.stack]
  rw [hz]
  exact of_not_not (fun np => bad ⟨h.Node,inferInstance,inferInstance,h.host,B,laws,h.scheme B he,np⟩)

theorem complete (p : Fm Empty)
    (h : ∀ (X : Type) [LinearOrder X] [Countable X] {R : Probe X} (B : Binary R),
      R.Laws → Scheme B → Fm.eval B Empty.elim (fun _ => R.ops.base) p) :
    Derivable p := by
  by_contra hn
  obtain ⟨X,order,count,R,B,laws,ind,np⟩ := countermodel hn
  exact np (h _ B laws ind)

end Replay.Host.Arith
