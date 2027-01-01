module

public import Cardinals.Triples.BlockBudget
public import Cardinals.Triples.InternalCompression

/-!
# Paired configurations as input to the block descent

The state predicate records the data left after a rule (including any
retained tests) at the actual source, pairing row and current column.
Only the future and the height change when a supported block restarts.
Neither is an argument of the predicate. Thus the height-independent
tests can be reused with exactly the same codes.

This file constructs Descent.Rules from local obligations on one table.
The successor and terminal rules, and the production of a limit reply,
are separate mathematical obligations. Definability of the configuration,
the numerical readout and the restart are proved here.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.Block
open Language Descent

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H B a b n m h l p S x U W base : V} {t : Valid q g e s}

/-- Arguments of P are block count, residual, source, row and current
column. A whole tuple of extra labels can be existentially bound in P. -/
def Current (t : Valid q g e s) (H B : V) (P : V → V → V → V → V → Prop)
    (b n S x U : V) : Prop :=
  Present t H B (coord t U 0) b ∧ Present t H B (coord t U 0) n ∧ P b n S x U

variable {P : V → V → V → V → V → Prop}

def Active (t : Valid q g e s) (H B : V) (P : V → V → V → V → V → Prop)
    (b n h l : V) : Prop :=
  ∃ S x U W, Available t H h B S ∧ Pair t h l S x U W ∧ Current t H B P b n S x U

def Held (t : Valid q g e s) (H B : V) (P : V → V → V → V → V → Prop)
    (b m h p : V) : Prop :=
  ∃ S x U W l, Available t H h B S ∧ Pair t h l S x U W ∧ Current t H B P b m S x U ∧
    Present t H B (coord t U 0) p

theorem active_defined (t : Valid q g e s) (H B : V) (d : ℒₒᵣ-relation₅ P) :
    ℒₒᵣ-relation₄ (Active t H B P) := by
  unfold Active Current
  apply Definable.exs
  apply Definable.exs
  apply Definable.exs
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₄.comp (P := Available t) <;> infer_instance
  apply Definable.and
  · exact Definable.substitution (l := 8)
      (f := ![(· 6), (· 7), (· 3), (· 2), (· 1), (· 0)]) (pair_arith t)
      (by simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.forall_fin_zero, and_true]; exact ⟨.projection _,.projection _,.projection _,
          .projection _,.projection _,.projection _⟩)
  apply Definable.and
  · apply DefinableRel₃.comp (P := Present t H)
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    · infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := Present t H)
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    · infer_instance
  apply DefinableRel₅.comp (P := P) <;> infer_instance

/-- A response names the predecessor explicitly and supplies the full
arithmetic graph at the new start. It has not yet replaced the future. -/
def Reply (t : Valid q g e s) (H B a : V) (P : V → V → V → V → V → Prop)
    (old h l : V) : Prop :=
  ∃ S x U W b m p, Available t H h B S ∧ Pair t h l S x U W ∧
    b+1 = old ∧ Present t H B (coord t U 0) old ∧ 0 < m ∧
    Budget t H B a (coord t U 0) m p ∧ P b m S x U

theorem Reply.read (answer : Reply t H B a P (b+1) h l) :
    ∃ m, 0 < m ∧ Held t H B P b m h (support a m) := by
  obtain ⟨S,x,U,W,k,m,p,av,pair,eq,old,pos,graph,state⟩ := answer
  have same : k = b := add_right_cancel eq
  subst k
  obtain ⟨rfl,pp,pm⟩ := graph.read
  exact ⟨m,pos,S,x,U,W,l,av,pair,
    ⟨Present.down (y := point t U 0) old (lt_add_one b).le,pm,state⟩,pp⟩

/-- No change of current time, row, source, tuple or table. The new
length is the actual assigned output, independent of the discarded one. -/
theorem Held.restart (z : Held t H B P b m (h+1) p) : Active t H B P b m h p := by
  obtain ⟨S,x,U,W,_,prev,pair,current,present⟩ := z
  obtain ⟨D,fresh,_,av⟩ := pair.restart prev present
  exact ⟨S,x,U,D,av,fresh,current⟩

theorem Reply.restart (answer : Reply t H B a P (b+1) (h+1) l) :
    ∃ m, 0 < m ∧ required a m + 1 < support a m ∧ support a m < s ∧
      Active t H B P b m h (support a m) := by
  obtain ⟨m,pos,held⟩ := answer.read
  refine ⟨m,pos,support_covers a m,?_,held.restart⟩
  obtain ⟨_,_,_,_,_,_,_,_,pr⟩ := held
  exact pr.bound

/-- These hypotheses concern the interpretation, never the F witness.
The third rule must produce a reply after spending one last edge. -/
structure Steps (t : Valid q g e s) (H B a base : V) (P : V → V → V → V → V → Prop) : Prop where
  defined : ℒₒᵣ-relation₅ P
  succ : ∀ b n h l, base ≤ h → 2*a+5 ≤ l → Active t H B P b (n+1) h l →
    ∃ l', l ≤ l'+(2*a+5) ∧ Active t H B P b n h l'
  terminal : ∀ h l, base ≤ h → a+2 ≤ l → ¬Active t H B P 0 0 h l
  limit : ∀ b h l, base ≤ h → Active t H B P (b+1) 0 h (l+1) → Reply t H B a P (b+1) h l

def Steps.rules (d : Steps t H B a base P) : Rules a base where
  active := Active t H B P
  defined := active_defined t H B d.defined
  held := Held t H B P
  succ := d.succ
  terminal := d.terminal
  limit := by
    intro b h l high one st
    obtain ⟨i,hi⟩ := le_iff_exists_add.mp one
    rw [hi,add_comm 1 i] at st
    exact (d.limit b h i high st).read
  restart _ _ _ _ _ z := z.restart

theorem Steps.no_start (d : Steps t H B a base P) (hb : 0 < b)
    (hh : base+b ≤ h) (hl : 1 ≤ l) : ¬Active t H B P b 0 h l :=
  d.rules.impossible_at_limit hb hh hl

end Cardinals.Triples.Code.Internal.Block
end
