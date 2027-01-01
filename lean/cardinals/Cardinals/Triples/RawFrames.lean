module

public import Cardinals.Triples.RawPool

/-!
# Recognizing the label frame and all tuple frames by their actions
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

def labelFrame (o d : V) :=
  ((∀ x, ((x ∈ (carrier (worldOf o))) → (∀ a, ((Ok d x a) ↔ (member o x a))))) ∧ (∀ f, (∀ x, ((x ∈
    (carrier (worldOf o))) → (∀ y, ((Live (worldOf o) f x y) → (∀ a, ((member o x a) → ((move d f ⟪x,y⟫ a)
    = (jump (worldOf o) f x y a))))))))))

instance labelFrame_def : ℒₒᵣ-relation[V] labelFrame := by
  unfold labelFrame
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := carrier)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel₃.comp (P := Ok) <;> infer_instance
    apply DefinableRel₃.comp (P := member) <;> infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    · infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₃.comp (P := member) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₄.comp (F := move)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance
  apply DefinableFunction₅.comp (F := jump)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  infer_instance

def accept (o n x a : V) :=
  (((tailAt a n) = 0) ∧ (∀ i, ((i < n) → (member o x (item a i)))))

instance accept_def : ℒₒᵣ-relation₄[V] accept := by
  unfold accept
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := tailAt) <;> infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel₃.comp (P := member)
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := item) <;> infer_instance

def tupleFrame (o n d : V) :=
  ((∀ x, ((x ∈ (carrier (worldOf o))) → (∀ a, ((Ok d x a) ↔ (accept o n x a))))) ∧ (∀ f, (∀ x, ((x ∈
    (carrier (worldOf o))) → (∀ y, ((Live (worldOf o) f x y) → (∀ a, ((accept o n x a) → (((tailAt (move d
    f ⟪x,y⟫ a) n) = 0) ∧ (∀ i, ((i < n) → ((item (move d f ⟪x,y⟫ a) i) = (jump (worldOf o) f x y (item a
    i))))))))))))))

instance tupleFrame_def : ℒₒᵣ-relation₃[V] tupleFrame := by
  unfold tupleFrame
  apply Definable.and
  · apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := carrier)
      apply DefinableFunction₁.comp (F := worldOf); infer_instance
    apply Definable.all
    apply Definable.biconditional
    · apply DefinableRel₃.comp (P := Ok) <;> infer_instance
    apply DefinableRel₄.comp (P := accept) <;> infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier)
    apply DefinableFunction₁.comp (F := worldOf); infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live)
    · apply DefinableFunction₁.comp (F := worldOf); infer_instance
    · infer_instance
    · infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := accept) <;> infer_instance
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := tailAt)
      · apply DefinableFunction₄.comp (F := move)
        · infer_instance
        · infer_instance
        · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
        infer_instance
      infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₂.comp (F := item)
    · apply DefinableFunction₄.comp (F := move)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
      infer_instance
    infer_instance
  apply DefinableFunction₅.comp (F := jump)
  · apply DefinableFunction₁.comp (F := worldOf); infer_instance
  · infer_instance
  · infer_instance
  · infer_instance
  apply DefinableFunction₂.comp (F := item) <;> infer_instance

variable (t : Valid false (graph (worldOf o)) (unit (worldOf o)) (carrier (worldOf o)))
  (hb : (point t (start o) (ht o)).val = base (worldOf o))

abbrev L := (domainFilter t hb).system t hb

theorem accept_iff (n x a : V) : accept o n x a ↔ Accepts (L t hb) n x a := by
  simp only [accept,member_iff t hb]
  rfl

theorem label_iff (d : V) : labelFrame o d ↔ Frame (L t hb) d := by
  simp only [labelFrame,member_iff t hb]
  constructor
  · intro h
    refine ⟨fun x => h.1 x x.property,?_⟩
    intro f x y a ha xy vy
    exact h.2 _ x x.property y (live_of hb f xy vy) a ha
  intro fr
  refine ⟨fun x hx => fr.valid ⟨x,hx⟩,?_⟩
  intro f x hx y live a ha
  obtain ⟨F,rfl⟩ := (action_iff (t := t) hb).mp live.1
  let X : Labels (carrier (worldOf o)) := ⟨x,hx⟩
  let Y : Labels (carrier (worldOf o)) := ⟨y,live.2.1⟩
  have xy : t.table.le (F.fn X) Y := by
    apply (t.rep.le _ _).mp
    rw [← eval_action F X]
    exact live.2.2.2
  exact fr.send F X Y a ha xy (fun e => live.2.2.1 (congrArg Subtype.val e))

theorem tuple_iff (n d : V) : tupleFrame o n d ↔ Frame (domain (L t hb) n) d := by
  simp only [tupleFrame,accept_iff t hb]
  constructor
  · intro h
    refine ⟨fun x => h.1 x x.property,?_⟩
    intro f x y a ha xy vy
    have e := h.2 _ x x.property y (live_of hb f xy vy) a ha
    apply Tuples.Maps.eq
    refine ⟨e.1,?_⟩
    intro i hi
    rw [actOne_eq]
    exact e.2 i hi
  intro fr
  refine ⟨fun x hx => fr.valid ⟨x,hx⟩,?_⟩
  intro f x hx y live a ha
  obtain ⟨F,rfl⟩ := (action_iff (t := t) hb).mp live.1
  let X : Labels (carrier (worldOf o)) := ⟨x,hx⟩
  let Y : Labels (carrier (worldOf o)) := ⟨y,live.2.1⟩
  have xy : t.table.le (F.fn X) Y := by
    apply (t.rep.le _ _).mp
    rw [← eval_action F X]
    exact live.2.2.2
  have eq := fr.send F X Y a ha xy (fun e => live.2.2.1 (congrArg Subtype.val e))
  change move d _ ⟪x,y⟫ a = moved (L t hb) n ⟪F.length,F.code,x,y⟫ a at eq
  rw [eq]
  exact ⟨(moved_maps _ _ _ _).1,fun i hi => moved_item (L t hb) n F.length F.code x y a hi⟩


end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
