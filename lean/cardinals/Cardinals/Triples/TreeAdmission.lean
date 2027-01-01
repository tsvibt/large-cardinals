module

public import Cardinals.Triples.TreeActionAbsolute
public import Cardinals.Triples.TreeCrossAbsolute
public import Cardinals.Triples.TreeHomAbsolute
public import Cardinals.Triples.TreePrefixAbsolute

/-!
# The same local admission test at an old width

The putative node need not be legal in either model. The children must
already belong to the target level. This is the induction hypothesis
when comparing the two sets of labels.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge.Witness
open Trees
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U E : V} (H : Witness k l d U)
  {t x y i a b f : ↥H.Target}

variable (src : Forest (succ (succ d)) E Interaction) (ht : t ∈ succ H.oldWidth)
  (eq : ∀ q ∈ t, ((H.J' E) ‘ q).val = E ‘ q.val)

include src ht eq

theorem val_law (r : Raw (H.J' E) x) (lt : len x ∈ t)
    (children : ∀ b ∈ (H.J' E) ‘ (len x), child x b ∈ (H.J' E) ‘ t) :
    Law Interaction (H.J' E) t x ↔ Law Interaction E t.val x.val := by
  obtain ⟨_,maskEq,lenEq,_⟩ := H.val_root r.root
  have cross : MaskCross (Trees.mask x) (len x) t ↔
      MaskCross (Trees.mask x.val) (len x.val) t.val := by
    rw [maskEq,lenEq]
    exact H.val_cross ht lt
  have can := H.val_canonical src ht r lt
  have pre := H.val_prefixes src ht eq r lt children
  have hom := H.val_childHom src ht eq r lt children
  constructor
  · rintro ⟨c,act,e,initial,p,h⟩
    obtain ⟨e',initial'⟩ := can.mp ⟨e,initial⟩
    exact ⟨cross.mp c,(H.val_interaction src ht r lt c children).mp act,
      e',initial',pre.mp p,hom.mp h⟩
  rintro ⟨c,act,e,initial,p,h⟩
  obtain ⟨e',initial'⟩ := can.mpr ⟨e,initial⟩
  have m := cross.mpr c
  exact ⟨m,(H.val_interaction src ht r lt m children).mpr act,
    e',initial',pre.mpr p,hom.mpr h⟩

omit src ht in
private theorem val_children (r : Raw (H.J' E) x) (lt : len x ∈ t) :
    (∀ b ∈ (H.J' E) ‘ (len x), child x b ∈ (H.J' E) ‘ t) ↔
    ∀ i ∈ E ‘ (len x.val), child x.val i ∈ ((H.J' E) ‘ t).val := by
  rw [(H.val_root r.root).2.2.1,← eq _ lt]
  apply H.val_bounded
  intro b hb
  rw [H.val_child r.root (by rwa [r.2.2])]
  rfl

/-- Both sides run the admission operator on the *same* set of
children, namely the underlying set of the current target level. -/
theorem val_admit :
    Admit t (H.J' E) (Law Interaction (H.J' E) t) ((H.J' E) ‘ t) x ↔
    Admit t.val E (Law Interaction E t.val) ((H.J' E) ‘ t).val x.val := by
  constructor
  · rintro (e | ⟨r,_,lt,p,c⟩)
    · exact .inl ((congrArg Subtype.val e).trans H.val_empty)
    obtain ⟨raw,_,l,_,dom⟩ := H.val_root r.root
    have law := (H.val_law src ht eq r lt c).mp p
    have rd : Raw E x.val :=
      ⟨raw.1,raw.2,by rw [dom,r.2.2,l,eq _ lt]⟩
    exact .inr ⟨rd,law.1.2.1,by rw [l]; exact lt,law,(H.val_children eq r lt).mp c⟩
  rintro (e | ⟨r,_,l,p,c⟩)
  · exact .inl (Subtype.ext (e.trans H.val_empty.symm))
  obtain ⟨raw,lt⟩ := H.lift_raw eq r l
  have children := (H.val_children eq raw lt).mpr c
  have law := (H.val_law src ht eq raw lt children).mpr p
  exact .inr ⟨raw,law.1.2.1,lt,law,children⟩

/-- First prove that every target label belongs to the source. Conversely,
if a source candidate passes the tests with target children, monotonicity
puts it in the source family. That family belongs to the target, so the
candidate can be read back there. Both inductions are inside the source. -/
theorem level_eq (member : E ‘ t.val ∈ H.Target) :
    ((H.J' E) ‘ t).val = E ‘ t.val := by
  obtain ⟨ts,tt⟩ := H.old_width_at ht
  have j := H.target_forest src
  let L := ((H.J' E) ‘ t).val
  let P := Law Interaction E t.val
  have stage (x : ↥H.Target) : x ∈ (H.J' E) ‘ t ↔ Admit t.val E P L x.val :=
    (j.stage _ tt x).trans (H.val_admit src ht eq)
  have sub : L ⊆ E ‘ t.val := by
    refine family_subset (s := t.val) (E := E) (P := P) ?_ (fun x => (src.stage _ ts x).mpr)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := H.val_mem.mp hz
    exact (stage x).mp hx
  refine subset_antisymm sub
    (family_subset (s := t.val) (E := E) (P := P) (fun x => (src.stage _ ts x).mp) ?_)
  intro z hz
  have inSource := (src.stage _ ts z).mpr (hz.mono sub)
  let x : ↥H.Target := ⟨z,H.ultra.transitive H.well member inSource⟩
  exact (stage x).mpr hz

end Cardinals.Triples.Huge.Witness
end
