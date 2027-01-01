module

public import Cardinals.Triples.SelectionCommands

/-!
# Two steps to name a common upper cell

Suppose every old cell has its top strictly below the initial column U.
Use U₀ as the new lower boundary, and use the next column for the cell.
The second edge supplies the eligibility witness at its target. A denial
of such a cell passes along the chain and fails there at the identity.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Code Code.Internal

namespace Layout
variable (D : Layout M)

/-- For b = 5 the new cell consists of the boundary U₀ and the six entries
of X through index 5. The same construction works for any prefix length. -/
structure NewCell (b U X W : M) : Prop where
  high : D.t.table.lt (point D.t D.B D.H) (point D.t U 0)
  gap : D.t.table.lt (point D.t U 0) (point D.t X 0)
  column : Column D.t b X
  below : D.t.table.lt (point D.t X b) (point D.t W 0)
  eligible : Position D.t X W b (b+1)

theorem newCell {b U X W : M} (height : b < D.h)
    (start : Available D.t D.H D.h D.B U)
    (first : Edge D.t D.h U X) (second : Edge D.t D.h X W) :
    D.NewCell b U X W :=
  ⟨start.start,first.sep zero_le zero_le,first.target.truncate height.le,
    second.sep height.le zero_le,second.at_pos (lt_add_one b) (lt_iff_succ_le.mp height)⟩

/-- The only decoding needed at the later column. At the extended old
assignment, the new cell may be used for the premises of the command. -/
def acceptsUpper (b U a : M) : Prop :=
  ∀ X W, D.NewCell b U X W → ∃ z, D.P.sat W
    (D.L.extend (point D.t U 0) (point D.t W 0) a) z

theorem no_upper_denial {b U a : M} (height : b < D.h)
    (good : D.atColumn (1+1) U a) (ok : D.acceptsUpper b U a) :
    ¬ D.P.command.holds U a := by
  intro cmd
  obtain ⟨⟨S,x,W,av,pa⟩,valid,_⟩ := good
  have start := pa.available av
  have chain := pa.future
  obtain ⟨X,first,tail⟩ := chain.split
  obtain ⟨Y,step,rest⟩ := (show Chain D.t D.h (0+1) X W by simpa using tail).split
  have second := rest.next step
  obtain ⟨z,hz⟩ := ok X W (D.newCell height start first second)
  have enough := lt_iff_succ_le.mp D.rh
  have yes := D.P.command.pass_chain chain enough start.start valid cmd
  have ext := D.L.extend_valid valid
    (D.t.table.le_of_lt ((first.trans second).sep zero_le zero_le)) chain.target.start
  exact D.P.deny (chain.target.truncate enough) ext yes z hz

end Layout

/-- Decode a trial of an alleged denial. Only the two finite edges and the
meaning of the premises at the extended assignment are required. -/
theorem Requests.upper (Q : Requests M) (T : Trials M) {s c : M}
    (hs : T.Open s) (ready : ∀ p ∈ Q.need ⟪0,c⟫, Q.chosen T s p)
    (rule : Q.Rule T c)
    (decode : ∃ h l, ∀ w, T.room h l w → T.fits (Q.need ⟪0,c⟫) w → T.sat w c →
      ∃ (D : Layout M) (b U a : M), b < D.h ∧ D.atColumn (1+1) U a ∧
        D.acceptsUpper b U a ∧ D.P.command.holds U a) :
    Q.Answer ⟪0,c⟫ (Q.chosen T s) := by
  by_contra no
  have cmd := (Q.command T hs ready rule).mpr no
  obtain ⟨h,l,read⟩ := decode
  have all : ∀ p ∈ insert c (Q.need ⟪0,c⟫), Q.chosen T s p := by
    intro p hp
    rcases mem_bitInsert_iff.mp hp with rfl | pm
    · exact cmd
    exact ready _ pm
  obtain ⟨w,cap,sat⟩ := (Q.plan T).common hs all h l
  obtain ⟨pos,needed⟩ := T.fits_insert.mp sat
  obtain ⟨D,_,_,_,high,good,ok,yes⟩ := read w cap needed pos
  exact D.no_upper_denial high good ok yes

end Cardinals.Triples.Selection
end
