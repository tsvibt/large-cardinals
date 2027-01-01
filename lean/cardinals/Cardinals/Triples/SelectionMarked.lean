module

public import Cardinals.Triples.SelectionCommon
public import Cardinals.Triples.InternalSeeds

/-!
# The empty condition and F

Separate the finite question from interpretation data. The witness w below
is a proof-side trial code. Its last coordinate is free for assignments,
past records and the current columns. All tests must use that same code.
No extra test is imposed on the F table.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace Ground.Marked
open Code Code.Internal

def marks (n h l : M) := h+1+(l+3+n)*(2*h+4)

/-- n is a fixed initial numerical reserve. H,L describe the available
height and future length, not necessarily the original number of marks. -/
def Room (n h l w : M) : Prop :=
  ∃ H L g e s B y, h ≤ H ∧ l ≤ L ∧ Data false g e s B (marks n H L) ∧
    w = ⟪H,L,g,e,s,B,y⟫

theorem room_def (n : M) : ℒₒᵣ-relation₃ (Room n) := by
  have : ℒₒᵣ-function₂[M] pair := FFL.FirstOrder.Defined.to_definable ⟨pair_defined.df⟩
  have : ℒₒᵣ-relation₅[M] (Data false) :=
    FFL.FirstOrder.Defined.to_definable ⟨(data_defined false).df⟩
  unfold Room
  iterate 7 apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₅.comp (P := Data false)
    all_goals first | infer_instance | unfold marks
    apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
    apply DefinableFunction₂.comp (F := (· * ·))
    · apply DefinableFunction₂.comp (F := (· + ·))
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·))
    · apply DefinableFunction₂.comp (F := (· * ·)) <;> infer_instance
    · infer_instance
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

/-- The same array restricted to an initial interval still witnesses F. -/
theorem fewer {g e s B m n : M} (d : Data false g e s B m) (le : n ≤ m) :
    Data false g e s B n := by
  obtain ⟨v,⟨mem,ord⟩,triples,quads⟩ := d
  simp only [Bool.false_eq_true, ↓reduceIte] at triples
  refine ⟨v,⟨fun i hi => mem i (hi.trans_le le),fun i hi j hj =>
    ord i (hi.trans_le le) j (hj.trans_le le)⟩,?_,?_⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact fun i hi j hj k hk => triples i (hi.trans_le le) j (hj.trans_le le) k (hk.trans_le le)
  exact fun i hi j hj k hk l hl =>
    quads i (hi.trans_le le) j (hj.trans_le le) k (hk.trans_le le) l (hl.trans_le le)

theorem open_iff (n : M) (test : M → M → Prop) (d : ℒₒᵣ-relation test) :
    (trials n test d).Open ∅ ↔ M↓[ℒₒᵣ] ⊧ F := by
  rw [Trials.open_empty, F, Code.sentence_iff]
  constructor
  · intro opn m
    obtain ⟨_,H,L,g,e,s,B,_,le,_,data,_⟩ := opn m 0
    have size : m ≤ marks n H L := le.trans (le_trans le_self_add le_self_add)
    let w := ⟪⟪g,e⟫,⟪s,B⟫⟫
    have a := (le_pair_left ⟪g,e⟫ ⟪s,B⟫).trans_lt (lt_add_one w)
    have b := (le_pair_right ⟪g,e⟫ ⟪s,B⟫).trans_lt (lt_add_one w)
    exact ⟨w+1,g,(le_pair_left _ _).trans_lt a,e,(le_pair_right _ _).trans_lt a,
      s,(le_pair_left _ _).trans_lt b,B,(le_pair_right _ _).trans_lt b,fewer data size⟩
  intro f h l
  obtain ⟨_,g,_,e,_,s,_,B,_,data⟩ := f (marks n h l)
  exact ⟨_,h,l,g,e,s,B,0,le_rfl,le_rfl,data,rfl⟩

/-- Extract a supported pair in the very same table as the trial. The
negative or positive tests on y still require their own interpretation. -/
theorem seed {n h l w : M} (room : Room n h l w) :
    ∃ H L g e s B y, h ≤ H ∧ l ≤ L ∧ w = ⟪H,L,g,e,s,B,y⟫ ∧
      ∃ d : Data false g e s B (marks n H L), ∃ S x U W,
        Available d.1 H H B S ∧ Pair d.1 H L S x U W ∧
        ∀ i ≤ n, Present d.1 H B (coord d.1 U 0) i := by
  obtain ⟨H,L,g,e,s,B,y,le,ge,d,eq⟩ := room
  obtain ⟨S,x,U,W,av,pa,sup⟩ := paired_supported (h := H) (l := L) (n := n) d le_rfl
  exact ⟨H,L,g,e,s,B,y,le,ge,eq,d,S,x,U,W,av,pa,
    fun _ hi => Present.down (y := point d.1 U 0) sup hi⟩

end Ground.Marked
end Cardinals.Triples.Selection
end
