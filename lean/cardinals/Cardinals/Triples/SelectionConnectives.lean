module

public import Cardinals.Triples.SelectionRecords
public import Cardinals.Triples.SelectionLogic

/-!
# Deriving the logical clauses from the signed commands

Both conjunction and existential quantification use an outer rejection
of a command. Disjunction and universal quantification are read by duality.
The negative atomic sign is checked using the two finite exclusions.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Requests
variable (Q : Requests M) (T : Trials M) (s : M)

/-- A finite interpretation and a syntactic check for one command, including
its previously named parameters. These are the hypotheses of the selection
theorem, with no hypothesis about the answer to this command. -/
structure Check (c : M) (E : M → Prop) (P : M → M → Prop) : Prop where
  ready : ∀ p ∈ Q.need ⟪0,c⟫, Q.chosen T s p
  rule : Q.Rule T c
  presentation : Q.Presents c E P

def Plain (c : M) (P : M → Prop) := Q.Check T s c (fun z => z = 0) (fun _ => P)

def Reject (b a : M) := Q.Plain T s b (fun p => p = a)

def Joint (a b c : M) : Prop :=
  ∃ u, Q.Plain T s u (fun p => p = a ∨ p = b) ∧ Q.Reject T s c u

/-- Names satisfying the selected qualifications are precisely the
allowed values for the new variable. -/
def Bind (name : M → Prop) (child : M → M) (c : M) : Prop :=
  ∃ u E, ∃ G : M → M → Prop, Q.Check T s u E (fun x => withTest (G x) (child x)) ∧
    Q.Reject T s c u ∧ ∀ x, (E x ∧ ∀ p, G x p → Q.chosen T s p) ↔ name x

variable {Q T s} {a b c : M}

theorem Check.command {E : M → Prop} {P : M → M → Prop}
    (h : Q.Check T s c E P) (hs : T.Open s) : Command (Q.chosen T s) c E P :=
  Q.command_of_presentation T hs h.ready h.rule h.presentation

theorem Plain.denial {P : M → Prop} (h : Q.Plain T s c P) (hs : T.Open s) :
    Denies (Q.chosen T s) c P := (Check.command h hs).unbound

theorem Reject.negation (h : Q.Reject T s b a) (hs : T.Open s) :
    Q.chosen T s b ↔ ¬Q.chosen T s a :=
  Rejects.iff (Plain.denial h hs)

theorem Joint.conj (h : Q.Joint T s a b c) (hs : T.Open s) :
    Q.chosen T s c ↔ Q.chosen T s a ∧ Q.chosen T s b := by
  obtain ⟨u,d,r⟩ := h
  have hd := d.denial hs
  unfold Denies at hd
  rw [r.negation hs,hd,not_not]
  exact ⟨fun g => ⟨g _ (.inl rfl),g _ (.inr rfl)⟩,
    fun ⟨ha,hb⟩ _ e => e.elim (fun eq => eq.symm ▸ ha) (fun eq => eq.symm ▸ hb)⟩

theorem Bind.exists_iff {name : M → Prop} {child : M → M} (h : Q.Bind T s name child c)
    (hs : T.Open s) :
    Q.chosen T s c ↔ ∃ x, name x ∧ Q.chosen T s (child x) := by
  obtain ⟨u,E,G,d,r,domain⟩ := h
  have hd := d.command hs
  unfold Command at hd
  rw [r.negation hs,hd,not_not]
  apply exists_congr
  intro x
  rw [← domain,withTest_iff,and_assoc]

end Requests

/-- A pair of readings satisfying the two finite closure checks from L2. -/
structure Opposite (Q : Requests M) (T : Trials M) (s a b : M) : Prop where
  checks : ∃ x y, Q.Reject T s x a ∧ Q.Reject T s y b ∧
    Clash T (Q.chosen T s) a b ∧ Clash T (Q.chosen T s) x y

theorem Opposite.iff {Q : Requests M} {T : Trials M} {s a b : M}
    (d : Opposite Q T s a b) (hs : T.Open s) :
    Q.chosen T s b ↔ ¬Q.chosen T s a := by
  obtain ⟨x,y,u,v,ab,xy⟩ := d.checks
  exact ((Q.plan T).signs (d := ⟨a,b⟩) hs (Requests.Plain.denial u hs)
    (Requests.Plain.denial v hs) ab xy).neg

end Cardinals.Triples.Selection
end
