module

public import Cardinals.Triples.AssignmentCodes
public import Cardinals.Triples.SelectionCompiler

/-!
# Concrete environment laws for the selection proof

Once a positive atom reads a binary relation on the assigned names, all
environment obligations of Selection.Environments follow. No comparison
for composite formulas or commands is part of the input.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Names

/-- R takes the relation tag (0 or 1) followed by the two name codes.
It is independent of the rest of the assignment. -/
structure Reads (D : Names M) (A : Logic ℒₛₑₜ M) (R : M → M → M → Prop) : Prop where
  ok : ∀ n e, A.ok n e
  names : ∀ x, A.name x ↔ D.name x
  binder : ∀ x e, A.push x e = push x e
  binary : ∀ {n k r v}, (ℒₛₑₜ).IsRel k r → IsSemitermVec ℒₛₑₜ k n v →
    ∀ e, A.sat e (qqRel k r v) ↔ R r (D.val e v.[0]) (D.val e v.[1])

namespace Reads
variable {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}
    (a : D.Reads A R)
    {n m e f w k r v p t : M}
include a

theorem shift_atom (move : D.Move n e f)
    (hr : (ℒₛₑₜ).IsRel k r) (hv : IsSemitermVec ℒₛₑₜ k n v) :
    A.sat f (shift ℒₛₑₜ (qqRel k r v)) ↔ A.sat e (qqRel k r v) := by
  have h0 : (0 : M) < k := by rw [(rels hr).1]; simp
  have h1 : (1 : M) < k := by rw [(rels hr).1]; simp
  rw [shift_rel hr hv.isUTerm,a.binary hr hv.termShiftVec,a.binary hr hv,
    nth_termShiftVec hv.isUTerm h0,nth_termShiftVec hv.isUTerm h1,
    D.shift_val move (hv.nth h0),D.shift_val move (hv.nth h1)]

theorem subst_atom (sub : D.Sub n m w e f) (hw : IsSemitermVec ℒₛₑₜ n m w)
    (hr : (ℒₛₑₜ).IsRel k r) (hv : IsSemitermVec ℒₛₑₜ k n v) :
    A.sat f (subst ℒₛₑₜ w (qqRel k r v)) ↔ A.sat e (qqRel k r v) := by
  have h0 : (0 : M) < k := by rw [(rels hr).1]; simp
  have h1 : (1 : M) < k := by rw [(rels hr).1]; simp
  rw [substs_rel hr hv.isUTerm,a.binary hr (hw.termSubstVec hv),a.binary hr hv,
    nth_termSubstVec hv.isUTerm h0,nth_termSubstVec hv.isUTerm h1,
    D.subst_val sub (hv.nth h0),D.subst_val sub (hv.nth h1)]

def environments : Environments A where
  move := D.Move
  moveDef := D.move_def
  lift := by
    intro n e f x h _ _ _
    rw [a.binder,a.binder]
    exact D.lift_move h x
  shifted := fun move _ _ => a.shift_atom move
  sub := D.Sub
  subDef := D.sub_def
  underBinder := by
    intro n m w e f x h _ _ hw _
    rw [a.binder,a.binder]
    exact D.lift_sub h hw x
  substituted := fun sub _ _ => a.subst_atom sub
  drop := fun {e} _ => ⟨_,a.ok _ _,D.drop e⟩
  fresh := by
    intro e x _ hx
    refine ⟨_,a.ok _ _,D.fresh e x,?_⟩
    rw [a.binder]
    exact D.fresh_sub e ((a.names _).mp hx)
  term := by
    intro e t _ _
    refine ⟨_,(a.names _).mpr (D.val_name e t),?_⟩
    rw [a.binder]
    exact D.single e t

/-- Simultaneous substitution for arbitrary internal arities and formulas. -/
theorem simultaneous (h : D.Sub n m w e f) (hw : IsSemitermVec ℒₛₑₜ n m w)
    (hp : IsSemiformula ℒₛₑₜ n p) : A.sat f (subst ℒₛₑₜ w p) ↔ A.sat e p :=
  A.subst_iff a.environments.subDef a.environments.underBinder
    a.environments.substituted h (a.ok _ _) (a.ok _ _) hw hp

theorem instantiate (ht : IsTerm ℒₛₑₜ t) (hp : IsSemiformula ℒₛₑₜ 1 p) (e : M) :
    A.sat e (substs1 ℒₛₑₜ t p) ↔ A.sat (push (D.val e t) e) p :=
  a.environments.one_iff (D.single e t) (a.ok _ _) (a.ok _ _) ht hp

theorem eigenvariable {x : M} (hx : D.name x) (hp : IsSemiformula ℒₛₑₜ 1 p) (e : M) :
    A.sat (addFree x e) (free ℒₛₑₜ p) ↔ A.sat (push x e) p := by
  rw [← a.binder]
  apply a.environments.open_iff (a.ok _ _) (a.ok _ _) ((a.names x).mpr hx) (D.fresh e x) _ hp
  rw [a.binder]
  exact D.fresh_sub e hx

end Reads
end Names

end Cardinals.Triples.Selection
end
