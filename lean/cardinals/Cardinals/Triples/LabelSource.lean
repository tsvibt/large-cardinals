module

public import Cardinals.Triples.LabelTrace

/-!
# Selecting the code of a source

A source specifies current data and the action on the parameter.
The data are evaluated at a time. A realizer has to give the specified
data at every slot, including the current one. Its existence is left
open in this file. Uniqueness makes its index arithmetical.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


structure Source (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  ok : V → V → Prop
  view : V → V → V
  move : V → V → V
  ok_def : ℒₒᵣ-relation ok
  view_def : ℒₒᵣ-function₂ view
  move_def : ℒₒᵣ-function₂ move

namespace Source

variable (P : Source V) (d : Filter V) {w x y z a c f g h : V}

def represents (w x h a : V) :=
  present a = P.view x h ∧
  ∀ f y, Live w f x y → present (jump w f x y a) = P.view y (P.move f h)

def good (d : Filter V) (w x h a : V) := d.valid w x a ∧ P.represents w x h a

theorem represents_def (w : V) : ℒₒᵣ-relation₃ (P.represents w) := by
  have := P.view_def
  have := P.move_def
  unfold represents
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := present); infer_instance
    apply DefinableFunction₂.comp (F := P.view) <;> infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₁.comp (F := present)
    apply DefinableFunction₅.comp (F := jump) <;> infer_instance
  apply DefinableFunction₂.comp (F := P.view)
  · infer_instance
  apply DefinableFunction₂.comp (F := P.move) <;> infer_instance

theorem good_def (w : V) : ℒₒᵣ-relation₃ (P.good d w) := by
  have := d.valid_def
  have := P.represents_def w
  unfold good
  apply Definable.and
  · apply DefinableRel₃.comp (P := d.valid) <;> infer_instance
  apply DefinableRel₃.comp (P := P.represents w) <;> infer_instance

def index (d : Filter V) (w x h : V) : V := open Classical in
  if ex : ∃ a, P.good d w x h a then Classical.choose ex else 0

theorem chosen (ex : ∃ a, P.good d w x h a) : P.good d w x h (P.index d w x h) := by
  unfold index
  split
  · exact Classical.choose_spec _
  contradiction

variable (t : Valid false (graph w) (unit w) (carrier w))
    {b : Labels (carrier w)} (hb : b.val = base w)

include t hb in
theorem unique (u : P.good d w x h a) (v : P.good d w x h c) : a = c :=
  d.extensional t hb u.1 v.1 ⟨u.2.1.trans v.2.1.symm,
    fun _ _ live => (u.2.2 _ _ live).trans (v.2.2 _ _ live).symm⟩

include t hb in
theorem index_def : ℒₒᵣ-function₂ (P.index d w) := by
  have := P.good_def d w
  have ar : ℒₒᵣ-relation₃[V] (fun a x h => P.good d w x h a ∨
      ((¬∃ c, P.good d w x h c) ∧ a = 0)) := by
    apply Definable.or
    · apply DefinableRel₃.comp (P := P.good d w) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply Definable.exs
      apply DefinableRel₃.comp (P := P.good d w) <;> infer_instance
    apply DefinableRel.comp (P := Eq) <;> infer_instance
  refine ar.of_iff fun v => ?_
  change v 0 = P.index d w (v 1) (v 2) ↔ _
  by_cases e : ∃ a, P.good d w (v 1) (v 2) a
  · have win := P.chosen d e
    constructor
    · intro eq
      exact .inl (eq.symm ▸ win)
    rintro (yes | no)
    · exact P.unique d t hb yes win
    exact (no.1 e).elim
  have bad : ¬P.good d w (v 1) (v 2) (v 0) := fun h => e ⟨_,h⟩
  simp [index,e,bad]

/-- All equations in this interface concern sources and actions alone.
There is no hypothesis prescribing the index of any source. -/
structure Laws (w : V) : Prop where
  legal : ∀ {x h}, P.ok x h → x ∈ carrier w ∧ π₁ (P.view x h) ∈ carrier w
  peer : ∀ {x h y}, P.ok x h → y ∈ carrier w → level w x y →
    P.ok y h ∧ P.view y h = P.view x h
  image : ∀ {x h f y}, P.ok x h → Live w f x y → P.ok y (P.move f h)
  still : ∀ {x h f y}, P.ok x h → Live w f x y → leq w y x → P.move f h = h
  fixed : ∀ {x h f y}, P.ok x h → Live w f x y → Fixes w f x →
    P.move f h = P.move (code w 0 0) h
  compose : ∀ {x h f y g z k}, P.ok x h → Live w f x y → Live w g y z →
    k ∈ actions w → Composite w f g k → P.move g (P.move f h) = P.move k h

include t hb in
theorem good_jump (r : P.Laws w) (ok : P.ok x h)
    (u : P.good d w x h a) (l : Live w f x y) :
    P.good d w y (P.move f h) (jump w f x y a) := by
  obtain ⟨i,rfl⟩ := (action_iff (t := t) hb).mp l.1
  let X : Labels (carrier w) := ⟨x,(r.legal ok).1⟩
  let Y : Labels (carrier w) := ⟨y,l.2.1⟩
  have le : leq w (zget (code w i.length i.code) X) Y := l.2.2.2
  rw [eval_action i X] at le
  refine ⟨(d.system t hb).push_valid i (x := X) (y := Y) (a := a) u.1 ((t.rep.le (i.fn X) Y).mp le)
    (fun e => l.2.2.1 (congrArg Subtype.val e)),u.2.2 _ _ l,?_⟩
  intro g z m
  obtain ⟨k,lk,comp⟩ := live_comp t hb (r.legal ok).1 l m
  rw [(d.fields t u.1).1.2.2.2 _ _ _ _ _ l m lk.1 comp,r.compose ok l m lk.1 comp]
  exact u.2.2 _ _ lk

end Source

end Cardinals.Triples.Code.Internal.LabelsPA
end
