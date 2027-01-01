module

public import Cardinals.Triples.LabelAdmission
public import Cardinals.Triples.LabelMonotone
public import Cardinals.Triples.LabelNumbers

/-!
# The bottom labels

A number keeps its data under every action. Its availability in
the trial can be restricted by any arithmetic predicate closed
under changing representatives and advancing the time. No readings
are stored. Both arguments are outside for any cell above the base.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


namespace Ground

variable {w o x y h a f : V} {B : V → Prop}

def source (w o : V) {B : V → Prop} (ar : ℒₒᵣ-predicate B) : Source V where
  ok x _ := x ∈ carrier w ∧ B x
  view _ _ := ⟪base w,o⟫
  move _ h := h
  ok_def := by
    apply Definable.and
    · apply DefinableRel.comp (P := (· ∈ ·))
      · infer_instance
      apply DefinableFunction₁.comp (F := carrier); infer_instance
    apply DefinablePred.comp (P := B); infer_instance
  view_def := by
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₁.comp (F := base); infer_instance
    infer_instance
  move_def := by infer_instance

variable (t : Valid false (graph w) (unit w) (carrier w))
    {b : Labels (carrier w)} (hb : b.val = base w)
    (ar : ℒₒᵣ-predicate B)

include t hb in
theorem laws (mono : ∀ x y, x ∈ carrier w → y ∈ carrier w → leq w x y → B x → B y) :
    (source w o ar).Laws w where
  legal := fun ok => ⟨ok.1,by
    change π₁ ⟪base w,o⟫ ∈ carrier w
    rw [pi₁_pair,← hb]
    exact b.property⟩
  peer := fun ok hy eq => ⟨⟨hy,mono _ _ ok.1 hy eq.1 ok.2⟩,rfl⟩
  image := fun ok l => ⟨l.2.1,mono _ _ ok.1 l.2.1 (live_le t hb ok.1 l) ok.2⟩
  still := fun _ _ _ => rfl
  fixed := fun _ _ _ => rfl
  compose := fun _ _ _ _ _ => rfl

theorem data_of (now : present a = ⟪base w,o⟫) : π₁ a = base w ∧ data a = o := by
  simpa only [present,pair_ext_iff] using now

theorem boundary_of (p : Payload w o) (e : data a = o) : boundary a = base w := by
  apply field_eq
  rw [Sole,e]
  exact ⟨p.addr,p.one⟩

include t hb in
theorem checks (d : Filter V) (p : Payload w o)
    (extra : ∀ x S a, x ∈ carrier w → B x → π₁ a = base w → data a = o →
      (∀ f y, Live w f x y → π₁ (jump w f x y a) = base w ∧ data (jump w f x y a) = o) →
      d.test w S x a) :
    (source w o ar).Checks d.ordered.signed.checked w := by
  intro x h a ok rep _ _
  obtain ⟨top,obs⟩ := data_of (w := w) (o := o) rep.1
  have addr := boundary_of p obs
  have baseMem : base w ∈ carrier w := hb ▸ b.property
  have self := (t.2.1 _ baseMem).2.2
  have same {f y : V} (l : Live w f x y) :
      π₁ (jump w f x y a) = base w ∧ data (jump w f x y a) = o :=
    data_of (rep.2 _ _ l)
  have fixed {f y : V} (l : Live w f x y) : level w (base w) (zget f (base w)) := by
    have rev := (mem_actions.mp l.1).1 _ baseMem self
    exact ⟨rev.2,rev.1⟩
  refine ⟨fun i hi => p.bound _ _ (obs ▸ hi),?_,?_,?_,extra x _ a ok.1 ok.2 top obs (fun _ _ => same)⟩
  · intro f y l
    obtain ⟨ft,fd⟩ := same l
    refine ⟨by rw [top,ft]; exact fixed l,?_,?_⟩
    · intro i _ bit
      rw [Flagged,fd,← obs]
      exact bit
    intro i _ _ _
    obtain ⟨it,id⟩ := same (live_unit t hb ok.1 l)
    simp [Better,ft,fd,it,id]
  · refine ⟨addr.symm ▸ baseMem,?_⟩
    intro f y l
    refine ⟨by rw [addr,boundary_of p (same l).2]; exact fixed l,?_⟩
    intro _ i r s u v tag _ bit
    exact (p.blank i _ tag (obs ▸ bit)).elim
  refine ⟨by rw [addr,top]; exact self,?_⟩
  intro i r s u v tag _ bit
  exact (p.blank i _ tag (obs ▸ bit)).elim

include t hb ar in
theorem admit (d : Filter V) (p : Payload w o)
    (mono : ∀ x y, x ∈ carrier w → y ∈ carrier w → leq w x y → B x → B y)
    (extra : ∀ x S a, x ∈ carrier w → B x → π₁ a = base w → data a = o →
      (∀ f y, Live w f x y → π₁ (jump w f x y a) = base w ∧ data (jump w f x y a) = o) →
      d.test w S x a)
    (hx : x ∈ carrier w) (visible : B x) :
    ∃ a, d.ordered.signed.checked.valid w x a ∧ π₁ a = base w ∧ data a = o ∧
      ∀ f y, Live w f x y → π₁ (jump w f x y a) = base w ∧ data (jump w f x y a) = o := by
  have u := (source w o ar).admit d.ordered.signed.checked t hb (laws t hb ar mono)
    (checks t hb ar d p extra) (x := x) (h := 0) ⟨hx,visible⟩
  obtain ⟨top,obs⟩ := data_of (w := w) (o := o) u.2.1
  exact ⟨_,u.1,top,obs,fun _ _ l => data_of (u.2.2 _ _ l)⟩

end Ground

end Cardinals.Triples.Code.Internal.LabelsPA
end
