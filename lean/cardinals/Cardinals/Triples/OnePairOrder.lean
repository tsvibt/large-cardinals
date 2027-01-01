module

public import Cardinals.Triples.OnePairReading

/-!
# All-slot inclusion from the current observations

For example, Here may compare the cells and include every signed
reading on each component of a pair. Now a local rollback check on
the fields in the enumeration suffices for both geometric comparisons.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.OnePair
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H h l r O D U W X Y T B p u v z : V}
    {t : Valid q g e s} {b a x y : Labels s}

variable (K : Slots t b) (Here : V → V → V → Prop)

/-- Use codes at the outer boundary so the resulting comparison
has the arithmetic arity required by Comparison. -/
def Every (d u v : V) : Prop :=
  ∀ (x : Labels s), x.val = d → ∀ (f : Action t b) (y : Labels s),
    t.table.le (f.fn x) y → y ≠ t.table.e →
      Here y (K.push f x y u) (K.push f x y v)

def allSlots : Comparison K where
  rel := Every K Here
  move f x y u v hu hv rel le vis := by
    intro y' eq j z high live
    have same : y' = y := Subtype.ext eq
    subst y'
    obtain ⟨c,hc⟩ := f.compose j
    have reach : t.table.le (c.fn x) z := by
      rw [hc]
      exact t.table.le_trans (j.map.le le) high
    have push (d : V) (hd : K.valid x d) :
        K.push j y z (K.push f x y d) = K.push c x z d :=
      K.compose f j c _ _ _ _ hc hd le vis high live
    rw [push u hu,push v hv]
    exact rel x rfl c z reach live

theorem allSlots_trans
    (tr : ∀ x u v z, Here x u v → Here x v z → Here x u z) :
    TransitiveAt (allSlots K Here) := by
  intro x u v z _ _ _ uv vz y eq f d le vis
  exact tr _ _ _ _ (uv y eq f d le vis) (vz y eq f d le vis)

theorem allSlots_here (hu : K.valid x u) (hv : K.valid x v) (vis : x ≠ t.table.e)
    (rel : (allSlots K Here).rel x u v) : Here x u v := by
  have h := rel x rfl (.unit t b) x (by simpa using t.table.le_refl x) vis
  change Here x (K.extend x x u) (K.extend x x v) at h
  rwa [K.extend_tied hu (t.table.tie_refl _) vis,
    K.extend_tied hv (t.table.tie_refl _) vis] at h

/-- Only test immediate fields at the last time, with the transported
cutoff. No all-slot order occurs in this hypothesis. -/
def LocalRollback (a x : Labels s) (u : V) : Prop :=
  ∀ (j : Action t b) (d : Labels s), j.fn x ≠ t.table.e →
    ∀ (i : Action t b), t.table.Fix i.fn (j.fn a) →
      t.table.le (i.fn (j.fn x)) d → d ≠ t.table.e →
      Here d (K.push i (j.fn x) d (K.push j x (j.fn x) u))
        (K.extend (j.fn x) d (K.push j x (j.fn x) u))

theorem allSlots_rollback (ba : t.table.lt b a) (hu : K.valid x u)
    (field : LocalRollback K Here a x u) : Rollback (allSlots K Here) a x u := by
  intro f y fix le vis y' eq j d high live
  have same : y' = y := Subtype.ext eq
  subst y'
  obtain ⟨i,fi,comm⟩ := lift_word j f ba fix
  obtain ⟨c,hc⟩ := f.compose j
  have law : c.fn = i.fn ∘ j.fn := by
    rw [hc]
    exact funext fun w => (comm w).symm
  have xy := t.table.le_trans (f.grows x) le
  have reach : t.table.le (i.fn (j.fn x)) d := by
    rw [comm]
    exact t.table.le_trans (j.map.le le) high
  have jx := t.table.le_trans (j.map.le xy) high
  have alive := t.table.tie_ne_of_le jx live
  have selfLe := t.table.le_refl (j.fn x)
  have p := field j d alive i fi reach live
  have first : K.push i (j.fn x) d (K.push j x (j.fn x) u) = K.push c x d u :=
    K.compose j i c _ _ _ _ law hu selfLe alive reach live
  have second : K.push j y d (K.push f x y u) = K.push c x d u :=
    K.compose f j c _ _ _ _ hc hu le vis high live
  rw [first,K.extend_push j hu selfLe alive jx live] at p
  rw [second,K.push_extend j hu xy vis high live]
  exact p

/-- The intersection over future slots is arithmetical for any
arithmetical local comparison. -/
theorem allSlots_arith (dh : ℒₒᵣ-relation₃ Here) :
    ℒₒᵣ-relation₃ (allSlots K Here).rel := by
  have ds := K.send_defined
  have d : ℒₒᵣ-relation₃[V] (fun x u v => x ∈ s →
      ∀ n w y, Allowed t b n w → y ∈ s → cmp q g e (run n g w x) y → (¬y = e) →
        Here y (K.send n w x y u) (K.send n w x y v)) := by
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    iterate 3 apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := Allowed t b) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply Definable.imp
    · apply DefinableRel₄.comp (P := cmp q)
      · infer_instance
      · infer_instance
      · apply DefinableFunction₄.comp (F := run) <;> infer_instance
      infer_instance
    apply Definable.imp
    · apply Definable.not
      apply DefinableRel.comp (P := Eq) <;> infer_instance
    apply DefinableRel₃.comp (P := Here)
    · infer_instance
    · apply DefinableFunction₅.comp (F := K.send) <;> infer_instance
    apply DefinableFunction₅.comp (F := K.send) <;> infer_instance
  refine d.of_iff ?_
  intro v
  constructor
  · intro h hx n w y hw hy le vis
    let f : Action t b := ⟨n,w,hw⟩
    exact h ⟨v 0,hx⟩ rfl f ⟨y,hy⟩
      ((t.rep.le (f.fn ⟨v 0,hx⟩) ⟨y,hy⟩).mp le) (fun z => vis (congrArg Subtype.val z))
  intro h x hx f y le vis
  have mem : v 0 ∈ s := hx ▸ x.property
  have ok := h mem f.length f.code y f.allowed y.property
  rw [← hx] at ok
  exact ok ((t.rep.le (f.fn x) y).mpr le) (fun z => vis (Subtype.ext z))

end Cardinals.Triples.Code.Internal.OnePair
end
