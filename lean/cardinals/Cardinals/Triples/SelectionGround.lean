module

public import Cardinals.Triples.SelectionMarked
public import Cardinals.Triples.OneColumnPrefix
public import Cardinals.Triples.OneColumnSeeds

/-!
# The empty condition for one column

Separate the finite question from interpretation data. The witness w below
is a proof-side trial code. Its last coordinate is free for assignments,
past records and the current columns. All tests must use that same code.
The full-triple construction remains in Ground.Marked.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Ground
open Code Code.Internal

def marks (n h l : M) := h+1+(l+3+n)

def Admits (g e s S n : M) :=
  Valid false g e s ∧ ∃ B, OneColumn.certificate g e s S n B

theorem admits_def : ℒₒᵣ-relation₅[M] Admits := by
  have vd : ℒₒᵣ-relation₃[M] (Valid false) :=
    FFL.FirstOrder.Defined.to_definable ⟨(valid_defined false).df⟩
  apply Definable.and
  · apply DefinableRel₃.comp (P := Valid false) <;> infer_instance
  apply Definable.exs
  exact Definable.substitution (l := 6)
    (f := ![(· 1),(· 2),(· 3),(· 4),(· 5),(· 0)])
    (show Language.Definable ℒₒᵣ (fun v : Fin 6 → M =>
      OneColumn.certificate (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
      from FFL.FirstOrder.Defined.to_definable ⟨OneColumn.certificate_defined.df⟩)
    (by simp only [Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.forall_fin_zero,and_true]
        exact ⟨.projection _,.projection _,.projection _,.projection _,.projection _,.projection _⟩)

/-- n is a fixed initial numerical reserve. H,L describe the available
height and future length, not necessarily the original number of marks. -/
def Room (n h l w : M) : Prop :=
  ∃ H L g e s B y, h ≤ H ∧ l ≤ L ∧ Admits g e s B (marks n H L) ∧
    w = ⟪H,L,g,e,s,B,y⟫

theorem room_def (n : M) : ℒₒᵣ-relation₃ (Room n) := by
  have : ℒₒᵣ-function₂[M] pair := FFL.FirstOrder.Defined.to_definable ⟨pair_defined.df⟩
  have : ℒₒᵣ-relation₅[M] (Admits) :=
    admits_def
  unfold Room
  iterate 7 apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₅.comp (P := Admits)
    all_goals first | infer_instance | unfold marks
    apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    infer_instance
  apply DefinableRel.comp (P := Eq)
  · infer_instance
  repeat' first | infer_instance | apply DefinableFunction₂.comp (F := pair)

def trials (n : M) (test : M → M → Prop) (d : ℒₒᵣ-relation test) : Trials M where
  room := Room n
  sat := test
  roomDef := room_def n
  satDef := d
  shrink hi lj := by
    rintro ⟨H,L,g,e,s,B,y,hh,ll,ok,rfl⟩
    exact ⟨H,L,g,e,s,B,y,hi.trans hh,lj.trans ll,ok,rfl⟩

/-- Preserve the table and the list, recomputing the bound array. -/
theorem fewer {g e s B m n : M} (d : Admits g e s B m) (le : n ≤ m) :
    Admits g e s B n := by
  obtain ⟨t,A,c⟩ := d
  exact ⟨t,c.truncate le⟩

theorem open_iff (n : M) (test : M → M → Prop) (d : ℒₒᵣ-relation test) :
    (trials n test d).Open ∅ ↔ M↓[ℒₒᵣ] ⊧ OneColumn.C := by
  rw [Trials.open_empty, OneColumn.sentence_iff]
  constructor
  · intro opn m
    obtain ⟨_,H,L,g,e,s,B,_,le,_,data,_⟩ := opn m 0
    have size : m ≤ marks n H L := le.trans (le_trans le_self_add le_self_add)
    obtain ⟨_,_,c⟩ := fewer data size
    exact OneColumn.check_of_certificate c
  intro f h l
  have pos : 0 < marks n h l := (_root_.zero_lt_one.trans_le le_add_self).trans_le le_self_add
  obtain ⟨_,bad | ⟨g,_,e,_,s,_,B,_,A,_,cert⟩⟩ := f (marks n h l)
  · exact (pos.ne' bad).elim
  exact ⟨_,h,l,g,e,s,B,0,le_rfl,le_rfl,⟨cert.1,A,cert⟩,rfl⟩

theorem open_of_f (n : M) (test : M → M → Prop) (d : ℒₒᵣ-relation test)
    (f : M↓[ℒₒᵣ] ⊧ F) : (trials n test d).Open ∅ :=
  (open_iff n test d).mpr ((Semantics.Imp.models_imply.mp
    (models_of_provable (M := M) inferInstance OneColumn.f_implies_c)) f)

/-- Extract a supported pair in the very same table as the trial. The
negative or positive tests on y still require their own interpretation. -/
theorem seed {n h l w : M} (room : Room n h l w) :
    ∃ H L g e s B y, h ≤ H ∧ l ≤ L ∧ w = ⟪H,L,g,e,s,B,y⟫ ∧
      ∃ d : Admits g e s B (marks n H L), ∃ S x U W,
        Available d.1 H H B S ∧ Pair d.1 H L S x U W ∧
        ∀ i ≤ n, Present d.1 H B (coord d.1 U 0) i := by
  obtain ⟨H,L,g,e,s,B,y,le,ge,d,eq⟩ := room
  obtain ⟨A,c⟩ := d.2
  obtain ⟨S,x,U,W,av,pa,sup⟩ := c.paired_supported (h := H) (l := L) (r := n)
    (le_self_add.trans le_self_add) le_add_self
  exact ⟨H,L,g,e,s,B,y,le,ge,eq,d,S,x,U,W,av,pa,
    fun _ hi => Present.down (y := point d.1 U 0) sup hi⟩

end Ground
end Cardinals.Triples.Selection
end
