module

public import Cardinals.Triples.RowReadback

/-!
# Realizing the arithmetic tests on bottom labels

The natural numbers of the quotient have literal bottom representatives.
If their numerical values are linearly ordered, no two distinct bottom
labels are identified by the second quotient. Consequently zero and
successor can be checked on the actual labels.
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

open Cardinals.Omega
open scoped Cardinals.Triples.Internal
variable {X C N : Type*} [Zero N] [LT N] {D : LabelData X C N}
    {L : D.Cells} {Q : Requests M} {T : Trials M} {s : M}

namespace LabelData.Cells

variable (ind : L.Induction) (h : L.rows.Codes)
    [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]
    (tri : ∀ i j : N, i < j ∨ i = j ∨ j < i)
    {x y : D.Label}

include tri in
theorem injective (hx : D.qcell x = D.bottom) (hy : D.qcell y = D.bottom)
    (eq : (L.bottom ind).val h x hx = (L.bottom ind).val h y hy) : x = y := by
  obtain ⟨i,hi⟩ := (D.bottom_iff x).mp hx
  obtain ⟨j,hj⟩ := (D.bottom_iff y).mp hy
  rcases tri i j with lt | rfl | gt
  · have m : (L.bottom ind).val h x hx ∈ (L.bottom ind).val h y hy :=
      h.obj_mem.mpr (h.has_of_mem (Or.inr ⟨i,j,hi,hj,lt⟩))
    exact (mem_irrefl _ (eq ▸ m)).elim
  · exact L.same_number hi hj
  have m : (L.bottom ind).val h y hy ∈ (L.bottom ind).val h x hx :=
    h.obj_mem.mpr (h.has_of_mem (Or.inr ⟨j,i,hj,hi,gt⟩))
  exact (mem_irrefl _ (eq ▸ m)).elim

include tri in
theorem order {i j : N} (hi : D.qnumber x = some i) (hj : D.qnumber y = some j) :
    (L.bottom ind).val h x ((D.bottom_iff _).mpr ⟨i,hi⟩) ∈
    (L.bottom ind).val h y ((D.bottom_iff _).mpr ⟨j,hj⟩) ↔ i < j := by
  constructor
  · intro m
    obtain ⟨z,e,eq⟩ := (h.mem_iff _ _).mp m
    obtain ⟨k,hk,lt⟩ := (L.at_bottom hj).mp e
    have g := injective ind h tri ((D.bottom_iff x).mpr ⟨i,hi⟩)
      ((D.bottom_iff z).mpr ⟨k,hk⟩) eq
    subst z
    rwa [Option.some.inj (hi.symm.trans hk)]
  exact fun lt => h.obj_mem.mpr (h.has_of_mem (Or.inr ⟨i,j,hi,hj,lt⟩))

end LabelData.Cells

namespace Rows.Naming
variable {U : Names M} {R : M → M → M → Prop} (p : L.rows.Naming U R)
    (ind : L.Induction) (h : L.rows.Codes)
    [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]

def bot (p : L.rows.Naming U R) (x : M) := U.name x ∧ D.qcell (p.label x) = D.bottom

include ind in
theorem bottom_cover (y : translation.Model h.World) :
    ∃ x, p.bot x ∧ (p.presents h).view x = y.val := by
  obtain ⟨z,hz,e⟩ := ((L.bottom ind).omega_iff h _).mp ((dom_iff _).mp y.dom)
  obtain ⟨x,hx,rfl⟩ := p.cover z ((L.bottom ind).wf h hz)
  refine ⟨x,⟨hx,hz⟩,?_⟩
  rw [(p.presents h).view_eq hx,e]
  exact p.value_eq h hx

/-- The graph checks here only have to recognize the literal zero
and successor of the selected bottom labels. -/
def tests (p : L.rows.Naming U R) (ind : L.Induction) (h : L.rows.Codes)
    [Nonempty h.World] [h.World↓[ℒₛₑₜ] ⊧* 𝗭]
    (tri : ∀ i j : N, i < j ∨ i = j ∨ j < i) (P : Plan M) (u : M)
    (nameDef : ℒₒᵣ-predicate p.bot) (value : M → M → M) (valueDef : ℒₒᵣ-function₂ value)
    (origin : ∀ x, p.bot x → p.label x = L.zero → P.ReadsAs u value 0 x)
    (next : ∀ x y, p.bot x → p.bot y → p.label y = L.next (p.label x) →
      P.Supports u (fun w => value w y = value w x + 1)) :
    (p.presents h).BottomTests P u where
  bot := p.bot
  botDef := nameDef
  cover := p.bottom_cover ind h
  value := value
  valueDef := valueDef
  zero := by
    intro x hx eq
    rw [(p.presents h).view_eq hx.1] at eq
    apply origin x hx
    apply LabelData.Cells.injective ind h tri hx.2 L.zero_cell
    exact ((p.value_eq h hx.1).symm.trans eq).trans ((L.bottom ind).zero_eq h).symm
  step := by
    intro x y hx hy _ eq
    rw [(p.presents h).view_eq hx.1,(p.presents h).view_eq hy.1] at eq
    apply next x y hx hy
    apply LabelData.Cells.injective ind h tri hy.2 ((L.bottom ind).closed _ hx.2)
    change p.value h y = SetTheory.succ (p.value h x) at eq
    rw [p.value_eq h hx.1,p.value_eq h hy.1] at eq
    exact eq.trans ((L.bottom ind).next_eq h hx.2).symm

end Rows.Naming

end Cardinals.Triples.Selection
end
