module

public import Cardinals.Triples.LabelPack

/-!
# Equality from observations at all slots

Program the intended data using only the present fields of the source
and its images. There is at most one admitted label realizing this
specification. The induction is in PA and works with nonstandard time
orders. The hypothesis never mentions equalities of stored indices.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


variable {w x y z a c f g : V}

def present (a : V) := ⟪π₁ a,data a⟫

instance present_def : ℒₒᵣ-function₁[V] present := by
  unfold present
  apply DefinableFunction₂.comp (F := pair)
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableFunction₁.comp (F := data); infer_instance

def Same (w x a c : V) :=
  present a = present c ∧
    ∀ f y, Live w f x y → present (jump w f x y a) = present (jump w f x y c)

instance same_def : ℒₒᵣ-relation₄[V] Same := by
  unfold Same
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₁.comp (F := present); infer_instance
    apply DefinableFunction₁.comp (F := present); infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live) <;> infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₁.comp (F := present)
    apply DefinableFunction₅.comp (F := jump) <;> infer_instance
  apply DefinableFunction₁.comp (F := present)
  apply DefinableFunction₅.comp (F := jump) <;> infer_instance

variable (t : Valid false (graph w) (unit w) (carrier w))
    {b : Labels (carrier w)} (hb : b.val = base w)

include t hb in
theorem live_comp (hx : x ∈ carrier w) (l : Live w f x y) (m : Live w g y z) :
    ∃ k, Live w k x z ∧ Composite w f g k := by
  obtain ⟨i,rfl⟩ := (action_iff (t := t) hb).mp l.1
  obtain ⟨j,rfl⟩ := (action_iff (t := t) hb).mp m.1
  obtain ⟨k,hk⟩ := i.compose j
  let X : Labels (carrier w) := ⟨x,hx⟩
  let Y : Labels (carrier w) := ⟨y,l.2.1⟩
  let Z : Labels (carrier w) := ⟨z,m.2.1⟩
  have l' : leq w (zget (code w i.length i.code) X) Y := l.2.2.2
  have m' : leq w (zget (code w j.length j.code) Y) Z := m.2.2.2
  rw [eval_action i X] at l'
  rw [eval_action j Y] at m'
  have reach : t.table.le (k.fn X) Z := by
    rw [hk]
    exact t.table.le_trans (j.map.le ((t.rep.le (i.fn X) Y).mp l'))
      ((t.rep.le (j.fn Y) Z).mp m')
  exact ⟨_,live_of hb k reach (fun e => m.2.2.1 (congrArg Subtype.val e)),
    composite_of i j k hk⟩

namespace Filter
variable (d : Filter V)

include t hb in
theorem same_jump (ha : d.valid w x a) (hc : d.valid w x c)
    (agree : Same w x a c) (live : Live w f x y) :
    Same w y (jump w f x y a) (jump w f x y c) := by
  refine ⟨agree.2 _ _ live,?_⟩
  intro g z next
  obtain ⟨k,lk,comp⟩ := live_comp t hb ((d.valid_iff _ _ _).mp ha).1 live next
  rw [(d.fields t ha).1.2.2.2 _ _ _ _ _ live next lk.1 comp,
      (d.fields t hc).1.2.2.2 _ _ _ _ _ live next lk.1 comp]
  exact agree.2 _ _ lk

include t hb in
theorem extensional (ha : d.valid w x a) (hc : d.valid w x c)
    (agree : Same w x a c) : a = c := by
  have := d.valid_def
  have ar : ℒₒᵣ-predicate[V] (fun n => ∀ x a c, rank w ⟪x,a⟫ < n →
      d.valid w x a → d.valid w x c → Same w x a c → a = c) := by
    apply Definable.all
    apply Definable.all
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·))
      · apply DefinableFunction₂.comp (F := rank)
        · infer_instance
        apply DefinableFunction₂.comp (F := pair) <;> infer_instance
      infer_instance
    apply Definable.imp
    · apply DefinableRel₃.comp (P := d.valid) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel₃.comp (P := d.valid) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel₄.comp (P := Same) <;> infer_instance
    apply DefinableRel.comp (P := Eq) <;> infer_instance
  have ind := Descent.induction ar (by simp) (by
    intro n ih x a c h va vc eq
    have top := congrArg pi₁ eq.1
    have now := congrArg pi₂ eq.1
    simp only [present,pi₁_pair,pi₂_pair] at top now
    have sa := (d.fields t va).1
    have sc := (d.fields t vc).1
    apply duplicate sa sc top now
    intro f y live high
    have earlier := (d.mem_prior _ _ _ _ _).mp (sa.1 f y live high)
    have other := (d.mem_prior _ _ _ _ _).mp (sc.1 f y live high)
    exact ih _ _ _ (earlier.2.trans_le (lt_succ_iff_le.mp h)) earlier.1 other.1
      (d.same_jump t hb va vc eq live))
  exact ind _ x a c (lt_add_one _) ha hc agree

end Filter

end Cardinals.Triples.Code.Internal.LabelsPA
end
