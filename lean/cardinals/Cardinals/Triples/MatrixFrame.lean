module

public import Cardinals.Triples.MatrixTable

/-!
# Coding the assignment sorts

An action in a rejection query is indexed only by its graph. The
composition axiom of slots makes transport independent of the chosen
word. Thus arbitrary bounded slot systems, including products, admit
a single finite frame.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 1500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w : V} {t : Valid false (graph w) (unit w) (carrier w)} {b : Labels (carrier w)}
    {L K : Slots t b} {r i j S U a : V}


structure Frame (L : Slots t b) (d : V) : Prop where
  valid : ∀ (x : Labels (carrier w)) (a : V), Ok d x a ↔ L.valid x a
  send : ∀ (f : Action t b) (x y : Labels (carrier w)) (a : V), L.valid x a →
    t.table.le (f.fn x) y → y ≠ t.table.e →
    move d (code w f.length f.code) ⟪x.val,y.val⟫ a = L.push f x y a

def Bounded (L : Slots t b) : Prop :=
  ∃ R : V, ∀ (x : Labels (carrier w)) (a : V), L.valid x a → a ≤ R

theorem bounded_labels (d : LabelsPA.Filter V) (t : Valid false (graph w) (unit w) (carrier w))
    (hb : b.val = base w) : Bounded (d.system t hb) :=
  ⟨d.scheme.table w,fun x a h =>
    (lt_of_mem_rng (show ⟪x.val,a⟫ ∈ d.scheme.table w from h)).le⟩

theorem Bounded.prod (l : Bounded L) (k : Bounded K) : Bounded (L.prod K) := by
  obtain ⟨R,hR⟩ := l
  obtain ⟨D,hD⟩ := k
  refine ⟨⟪R,D⟫,fun x a h => ?_⟩
  have bound := pair_le_pair (hR x _ h.1) (hD x _ h.2)
  rwa [pair_unpair] at bound

theorem same_action (f g : Action t b) (eq : code w f.length f.code = code w g.length g.code)
    {x y : Labels (carrier w)} (ha : L.valid x a) (xy : t.table.le (f.fn x) y)
    (vy : y ≠ t.table.e) : L.push f x y a = L.push g x y a := by
  have e : g.fn = (Action.unit t b).fn ∘ f.fn := by
    rw [Action.unit_fn,Function.id_comp]
    funext z
    apply Subtype.ext
    rw [← eval_action,← eval_action,eq]
  exact (L.extend_tied (L.push_valid f ha xy vy) (t.table.tie_refl _) vy).symm.trans
    (L.compose f (.unit t b) g x y y a e ha xy vy (by rw [Action.unit_apply]; exact t.table.le_refl _) vy)

theorem representatives (t : Valid false (graph w) (unit w) (carrier w))
    (hb : b.val = base w) :
    ∃ R : V, ∀ f ∈ actions w, Allowed t b (π₁ (zget R f)) (π₂ (zget R f)) ∧
      f = code w (π₁ (zget R f)) (π₂ (zget R f)) := by
  have ar : ℒₒᵣ-relation[V] (fun f z => f ∈ actions w →
      Allowed t b (π₁ z) (π₂ z) ∧ f = code w (π₁ z) (π₂ z)) := by
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply Definable.and
    · apply DefinableRel.comp (P := Allowed t b)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₃.comp (F := code)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  obtain ⟨R,hR⟩ := array_choice (n := actions w) ar (by
    intro f _
    by_cases h : f ∈ actions w
    · obtain ⟨a,rfl⟩ := (action_iff (t := t) hb).mp h
      exact ⟨⟪a.length,a.code⟫,fun _ => by simp only [pi₁_pair,pi₂_pair,and_true]; exact a.allowed⟩
    exact ⟨0,fun hf => (h hf).elim⟩)
  exact ⟨R,fun f h => hR f (lt_of_mem h) h⟩

theorem Bounded.frame (h : Bounded L) (hb : b.val = base w) :
    ∃ d, Frame L d := by
  obtain ⟨D,hD⟩ := h
  obtain ⟨R,hR⟩ := representatives t hb
  have da := L.defined
  have ds := L.send_defined
  have ar : ℒₒᵣ-predicate[V] (fun v => L.valid (π₁ v) (π₂ v)) := by
    apply DefinableRel.comp (P := L.valid)
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  obtain ⟨A,hA⟩ := finite_part ar (⟪carrier w,D⟫ + 1)
  have tr : ℒₒᵣ-relation[V] (fun v z =>
      z = L.send (π₁ (zget R (π₁ v))) (π₂ (zget R (π₁ v)))
        (π₁ (π₂ v)) (π₁ (π₂ (π₂ v))) (π₂ (π₂ (π₂ v)))) := by
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₅.comp (F := L.send)
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₂.comp (F := zget)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₂.comp (F := zget)
      · infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    · apply DefinableFunction₁.comp (F := pi₁)
      apply DefinableFunction₁.comp (F := pi₂)
      apply DefinableFunction₁.comp (F := pi₂); infer_instance
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  obtain ⟨T,hT⟩ := array_choice (n := ⟪actions w,carrier w,carrier w,D⟫+1)
    tr (fun _ _ => ⟨_,rfl⟩)
  refine ⟨⟪A,T⟫,?_,?_⟩
  · intro x a
    simp only [Ok,pi₁_pair,hA,pi₂_pair]
    exact ⟨And.right,fun yes => ⟨lt_succ_iff_le.mpr
      (pair_le_pair (lt_of_mem x.property).le (hD x a yes)),yes⟩⟩
  intro f x y a ha xy vy
  have hf := (action_iff (t := t) hb).mpr ⟨f,rfl⟩
  obtain ⟨ok,eq⟩ := hR _ hf
  let g : Action t b := ⟨_,_,ok⟩
  have lt := lt_succ_iff_le.mpr (pair_le_pair (lt_of_mem hf).le
    (pair_le_pair (lt_of_mem x.property).le (pair_le_pair (lt_of_mem y.property).le (hD x a ha))))
  rw [same_action f g eq ha xy vy]
  simpa only [move,pi₁_pair,pi₂_pair,Slots.push,g] using hT _ lt

end Cardinals.Triples.Code.Internal.MatrixPA
end
