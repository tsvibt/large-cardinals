module

public import Cardinals.Triples.LabelTests

/-!
# Monotonicity on lower pairs

Read the comparison of each input over every action and target.
Only labels with top strictly below the boundary are looked up.
A replacement outside this range has the same default answer.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


open OnePair

def Includes (w x u v : V) :=
  ∀ f y, Live w f x y → Better y (jump w f x y u) (jump w f x y v)

instance includes_def : ℒₒᵣ-relation₄[V] Includes := by
  unfold Includes
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Live) <;> infer_instance
  apply DefinableRel₃.comp (P := Better)
  · infer_instance
  · apply DefinableFunction₅.comp (F := jump) <;> infer_instance
  apply DefinableFunction₅.comp (F := jump) <;> infer_instance

def Upward (w S x a : V) :=
  leq w (boundary a) (π₁ a) ∧
  ∀ i r s u v, (i = 2 ∨ i = 3) → (¬Outside w a ⟪u,v⟫) → ⟪i,r,s,u,v⟫ ∈ data a →
    ∀ p q, ⟪x,p⟫ ∈ S → ⟪x,q⟫ ∈ S → Includes w x u p → Includes w x v q →
      ⟪i,r,s,p,q⟫ ∈ data a

set_option maxHeartbeats 500000 in
instance upward_def : ℒₒᵣ-relation₄[V] Upward := by
  unfold Upward
  apply Definable.and
  · apply DefinableRel₃.comp (P := leq)
    · infer_instance
    · apply DefinableFunction₁.comp (F := boundary); infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.all
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply Definable.or
    · apply DefinableRel.comp (P := Eq) <;> infer_instance
    apply DefinableRel.comp (P := Eq) <;> infer_instance
  apply Definable.imp
  · apply Definable.not
    apply DefinableRel₃.comp (P := Outside)
    · infer_instance
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    apply DefinableFunction₁.comp (F := data); infer_instance
  apply Definable.all
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ∈ ·))
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Includes) <;> infer_instance
  apply Definable.imp
  · apply DefinableRel₄.comp (P := Includes) <;> infer_instance
  apply DefinableRel.comp (P := (· ∈ ·))
  · apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableFunction₁.comp (F := data); infer_instance

namespace Filter

variable (d : Filter V)

def ordered : Filter V where
  test w S x a := Upward w S x a ∧ d.test w S x a
  arith := by
    have := d.arith
    apply Definable.and
    · apply DefinableRel₄.comp (P := Upward) <;> infer_instance
    apply DefinableRel₄.comp (P := d.test) <;> infer_instance

variable {w a i u v p q : V} (t : Valid false (graph w) (unit w) (carrier w))
    {b x : Labels (carrier w)} (hb : b.val = base w)

theorem includes_iff :
    Includes w x u v ↔ (d.comparison t hb).rel x u v := by
  constructor
  · intro h y e f z le vz
    have eq : y = x := Subtype.ext e
    subst y
    exact h _ _ (live_of hb f le vz)
  intro h c y live
  obtain ⟨f,rfl⟩ := (action_iff (t := t) hb).mp live.1
  have le := live.2.2.2
  rw [eval_action f x] at le
  exact h x rfl f ⟨y,live.2.1⟩ ((t.rep.le (f.fn x) ⟨y,live.2.1⟩).mp le)
    (fun e => live.2.2.1 (congrArg Subtype.val e))

def pairOrder : Comparison ((d.labels t hb).prod (d.labels t hb)) where
  rel x u v := (d.comparison t hb).rel x (π₁ u) (π₁ v) ∧
    (d.comparison t hb).rel x (π₂ u) (π₂ v)
  move f x y u v hu hv h le vy := by
    constructor
    · simpa only [Slots.push,Slots.prod,pi₁_pair] using
        (d.comparison t hb).move f x y _ _ hu.1 hv.1 h.1 le vy
    simpa only [Slots.push,Slots.prod,pi₂_pair] using
      (d.comparison t hb).move f x y _ _ hu.2 hv.2 h.2 le vy

theorem pair_trans : TransitiveAt (d.pairOrder t hb) := by
  intro x u v z hu hv hz uv vz
  exact ⟨d.transitive t hb x _ _ _ hu.1 hv.1 hz.1 uv.1 vz.1,
    d.transitive t hb x _ _ _ hu.2 hv.2 hz.2 uv.2 vz.2⟩

theorem pair_arith : ℒₒᵣ-relation₃ (d.pairOrder t hb).rel := by
  have := d.comparison_arith t hb
  unfold pairOrder
  apply Definable.and
  · apply DefinableRel₃.comp (P := (d.comparison t hb).rel)
    · infer_instance
    all_goals apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableRel₃.comp (P := (d.comparison t hb).rel)
  · infer_instance
  all_goals apply DefinableFunction₁.comp (F := pi₂); infer_instance

theorem pair_rollback {c : Labels (carrier w)}
    (h : Rollback (d.comparison t hb) c x (π₁ u))
    (k : Rollback (d.comparison t hb) c x (π₂ u)) :
    Rollback (d.pairOrder t hb) c x u := by
  intro f y fix le vy
  constructor
  · simpa only [Slots.extend,Slots.push,Slots.prod,pi₁_pair] using h f y fix le vy
  simpa only [Slots.extend,Slots.push,Slots.prod,pi₂_pair] using k f y fix le vy


include t in
theorem upward (ha : (d.ordered.signed.checked).valid w x a) : Upward w ((d.ordered.signed.checked).prior w x a) x a :=
  ((d.ordered.signed.checked).fields t ha).2.2.2.1

include t in
theorem lower_mem (ha : (d.ordered.signed.checked).valid w x a) (hu : (d.ordered.signed.checked).valid w x u)
    (low : ¬leq w (boundary a) (π₁ u)) : ⟪x.val,u⟫ ∈ (d.ordered.signed.checked).prior w x a := by
  have pre := d.upward t ha
  have bd := (d.ordered.coherent t ha).1
  have ma := (((d.ordered.signed.checked).valid_iff _ _ _).mp ha).2.1
  have mu := (((d.ordered.signed.checked).valid_iff _ _ _).mp hu).2.1
  have earlier : Earlier w (key ⟪x.val,u⟫) (key ⟪x.val,a⟫) := by
    simp only [Earlier,key,pi₁_pair,pi₂_pair]
    exact .inr ⟨(t.rep.tied x x).mpr (t.table.tie_refl x),
      fun h => low ((t.2.2.2 _ bd _ ma _ mu).2 pre.1 h)⟩
  exact ((d.ordered.signed.checked).prior_iff t ((d.ordered.signed.checked).legal_of ha) earlier).mpr hu

set_option maxHeartbeats 800000 in
theorem improve (sign : i = 2 ∨ i = 3) (vx : x ≠ t.table.e)
    (ha : (d.ordered.signed.labels t hb).valid x a) (hu : (d.ordered.signed.labels t hb).valid x u) (hv : (d.ordered.signed.labels t hb).valid x v)
    (hp : (d.ordered.signed.labels t hb).valid x p) (hq : (d.ordered.signed.labels t hb).valid x q)
    (up : (d.ordered.signed.comparison t hb).rel x u p)
    (vq : (d.ordered.signed.comparison t hb).rel x v q)
    (r s : V) (h : Answer w a i ⟪r,s,u,v⟫) : Answer w a i ⟪r,s,p,q⟫ := by
  have eq := (allSlots_here (d.ordered.signed.labels t hb) Better hu hp vx up).1
  have eq' := (allSlots_here (d.ordered.signed.labels t hb) Better hv hq vx vq).1
  simp only [Answer,pi₂_pair] at h ⊢
  have same : Outside w a ⟪u,v⟫ ↔ Outside w a ⟪p,q⟫ := by
    simp only [Outside,pi₁_pair,pi₂_pair,eq,eq']
  rcases h with ⟨bad,tag⟩ | ⟨low,bit⟩
  · exact .inl ⟨same.mp bad,tag⟩
  have inside := mt same.mpr low
  refine .inr ⟨inside,?_⟩
  simp only [Outside,pi₁_pair,pi₂_pair] at inside
  exact (d.upward t ha).2 _ _ _ _ _ sign low bit _ _
    (d.lower_mem t ha hp (fun e => inside (.inl e)))
    (d.lower_mem t ha hq (fun e => inside (.inr e)))
    ((d.ordered.signed.includes_iff t hb).mpr up)
    ((d.ordered.signed.includes_iff t hb).mpr vq)

theorem increasing (sign : i = 2 ∨ i = 3) :
    Increasing (d.ordered.signed.pairOrder t hb) (d.ordered.reading t hb sign) := by
  intro T a u v col ha hu hv h z
  simp only [reading,observes,pi₁_pair,pi₂_pair] at z ⊢
  exact d.improve t hb sign col.start ha hu.1 hu.2 hv.1 hv.2 h.1 h.2 _ _ z

end Filter

end Cardinals.Triples.Code.Internal.LabelsPA
end
