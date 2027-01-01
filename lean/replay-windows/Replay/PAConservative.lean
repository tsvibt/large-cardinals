module
public import Replay.PAExpansion
public import Replay.PACountermodel
public import Replay.PASound
public import Replay.PAUnique
public import Replay.BinaryPA

@[expose] public section

/-! Countable countermodels for ordinary PA. Binary arithmetic
is conservative on the original language and every formula of the
extended theory has a translation preserving provability. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith Ground

variable {X : Type} [LinearOrder X] {A : Probe X} {B : Binary A} {p : Fm Empty}

theorem countermodel (hp : Pure p) (hn : ¬ Derivable p) :
    ∃ (Y : Type) (_ : LinearOrder Y) (_ : Countable Y) (R : Probe Y) (k : Y → Y → Y),
      Basic R.ops ∧ Scheme R k ∧ ¬ Fm.raw R k (fun _ => R.ops.base) p := by
  by_contra bad
  refine hn ⟨hp,project_proof (p := .imp axioms p) ⟨pure_axioms,hp⟩ ?_⟩
  apply finite_proof
  intro v hv
  have h : Valid v := hv
  change v (.sat (.imp axioms p) [])
  rw [h.truth,Fm.raw,raw_axioms]
  intro laws
  have hz : h.stack [] = fun _ => h.host.ops.base := by
    funext i
    simp [Valid.stack]
  rw [hz]
  exact of_not_not fun np =>
    bad ⟨h.Node,inferInstance,inferInstance,h.host,h.key,laws,h.paScheme,np⟩

theorem complete (hp : Pure p)
    (h : ∀ (Y : Type) [LinearOrder Y] [Countable Y] (R : Probe Y) (k : Y → Y → Y),
      Basic R.ops → Scheme R k → Fm.raw R k (fun _ => R.ops.base) p) :
    Derivable p := by
  by_contra hn
  obtain ⟨Y,ord,count,R,k,laws,ind,np⟩ := countermodel hp hn
  exact np (h Y R k laws ind)

theorem reduct (h : A.Laws) (ind : Arith.Scheme B) : Basic A.ops ∧ Scheme A B.key := by
  have l := h.basic
  refine ⟨⟨l.succ_ne_zero,l.succ_inj,l.pred,l.add_zero,l.add_next,l.mul_zero,l.mul_next,
    l.least,l.next_le⟩,?_⟩
  intro q _ ρ
  simp only [Fm.raw_eval]
  exact ind q ρ

/-- On an existing binary model the arithmetical graphs recover
the original operations, including at nonstandard arguments. -/
theorem raw_translate [Countable X] (h : A.Laws) (ind : Arith.Scheme B)
    (ρ : ℕ → X) (p : Fm Empty) :
    Fm.raw A B.key ρ (translate p) ↔ Fm.eval B Empty.elim ρ p := by
  obtain ⟨b,s⟩ := reduct h ind
  obtain ⟨R,C,l,_,j⟩ := expand b s
  exact (j.eval ρ p).trans (expansion_eq h ind l j p ρ).symm

/-- Transfer a binary proof whenever the proposed PA conclusion agrees
with the binary sentence in every countable binary model. -/
theorem transfer {q : Fm Empty} (hp : Pure p)
    (agree : ∀ (Y : Type) [LinearOrder Y] [Countable Y] {R : Probe Y} (C : Binary R),
      R.Laws → Arith.Scheme C → ∀ ρ, Fm.eval C Empty.elim ρ q → Fm.raw R C.key ρ p)
    (proof : Arith.Derivable q) : Derivable p := by
  apply complete hp
  intro Y ord count R k h ind
  obtain ⟨S,C,l,i,j⟩ := expand h ind
  rw [hp.raw_congr j.same k C.key,j.same]
  exact agree Y C l i _ (proof.sound C l i)

theorem translate_iff (p : Fm Empty) :
    Derivable (translate p) ↔ Arith.Derivable p := by
  constructor
  · intro hp
    apply Arith.complete
    intro Y ord count R C h ind
    exact (raw_translate h ind _ p).mp (hp.sound (reduct h ind).1 (reduct h ind).2)
  exact transfer (pure_translate p)
    (fun _ _ _ _ _ h ind ρ => (raw_translate h ind ρ p).mpr)

theorem conservative (hp : Pure p) : Derivable p ↔ Arith.Derivable p := by
  constructor
  · intro proof
    apply Arith.complete
    intro Y ord count R C h ind
    exact (Fm.raw_eval C _ _).mp (proof.sound (reduct h ind).1 (reduct h ind).2)
  exact transfer hp (fun _ _ _ _ C _ _ ρ => (Fm.raw_eval C ρ p).mpr)

/-- Keep a pure consequent literally unchanged. -/
theorem transfer_imp {q : Fm Empty} (hp : Pure p) (proof : Arith.Derivable (.imp q p)) :
    Derivable (.imp (translate q) p) := by
  refine transfer (q := .imp q p) ⟨pure_translate q,hp⟩ ?_ proof
  intro Y ord count R C h ind ρ
  rw [Fm.eval,Fm.raw,raw_translate h ind,Fm.raw_eval]
  exact id

end Replay.Host.PA
