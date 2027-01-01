module

public import Cardinals.Triples.TupleMap

/-!
# The physical domain at an arbitrary arithmetic length

A tuple has zero tail and all its coordinates belong to the same
label system. Extending the length is exactly the product used by
the formula compiler, including the action on invalid inputs.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w : V} {t : Valid false (graph w) (unit w) (carrier w)}
    {b : Labels (carrier w)} {L K : Slots t b} {r i j S U n m a u v x y z k d : V}

def Accepts (L : Slots t b) (n x a : V) :=
  tailAt a n = 0 ∧ ∀ i < n, L.valid x (item a i)

theorem accepts_def (L : Slots t b) : ℒₒᵣ-relation₃ (Accepts L) := by
  have := L.defined
  unfold Accepts
  apply Definable.and
  · apply DefinableRel.comp (P := Eq)
    · apply DefinableFunction₂.comp (F := tailAt) <;> infer_instance
    infer_instance
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· < ·)) <;> infer_instance
  apply DefinableRel.comp (P := L.valid)
  · infer_instance
  apply DefinableFunction₂.comp (F := item) <;> infer_instance

theorem accepts_next (L : Slots t b) (n x a : V) :
    Accepts L (n+1) x a ↔ Accepts L n x (π₁ a) ∧ L.valid x (π₂ a) := by
  unfold Accepts
  rw [tail_shift,split_all]
  simp only [item_shift,item_zero,and_assoc]

def domain (L : Slots t b) (n : V) : Slots t b where
  valid := Accepts L n
  send m u x y a := moved L n ⟪m,u,x,y⟫ a
  defined := by
    have := accepts_def L
    apply DefinableRel₃.comp (P := Accepts L) <;> infer_instance
  send_defined := by
    have := moved_def L
    apply DefinableFunction₃.comp (F := moved L)
    · infer_instance
    · apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair)
      · infer_instance
      apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    infer_instance
  closed f x y a ha xy vy := by
    refine ⟨(moved_maps _ _ _ _).1,fun i hi => ?_⟩
    rw [moved_item _ _ _ _ _ _ _ hi]
    exact L.closed f x y _ (ha.2 _ hi) xy vy
  identity x y a ha xy vy := by
    apply unique n _ _ (moved_maps _ _ _ _).1 ha.1
    intro i hi
    rw [moved_item _ _ _ _ _ _ _ hi]
    exact L.identity x y _ (ha.2 _ hi) xy vy
  compose f d c x y z a eq ha xy vy yz vz := by
    apply unique n _ _ (moved_maps _ _ _ _).1 (moved_maps _ _ _ _).1
    intro i hi
    simp only [moved_item L n _ _ _ _ _ hi]
    exact L.compose f d c x y z _ eq (ha.2 _ hi) xy vy yz vz
  fixed f x y a ha fix xy vy := by
    apply unique n _ _ (moved_maps _ _ _ _).1 (moved_maps _ _ _ _).1
    intro i hi
    simp only [moved_item L n _ _ _ _ _ hi]
    exact L.fixed f x y _ (ha.2 _ hi) fix xy vy

theorem slots_ext {A C : Slots t b} (h : A.valid = C.valid) (q : A.send = C.send) :
    A = C := by
  cases A
  cases C
  cases h
  cases q
  rfl

theorem domain_next (L : Slots t b) (n : V) :
    domain L (n+1) = (domain L n).prod L := by
  apply slots_ext
  · funext x a
    exact propext (accepts_next L n x a)
  funext m u x y a
  exact (moved_next L n ⟪m,u,x,y⟫ a).trans
    (congrArg (pair (moved L n ⟪m,u,x,y⟫ (π₁ a))) (actOne_eq L m u x y (π₂ a)))

theorem push_item (L : Slots t b) (f : Action t b) (x y : Labels (carrier w))
    (a : V) (hi : i < n) :
    item ((domain L n).push f x y a) i = L.push f x y (item a i) :=
  moved_item _ _ _ _ _ _ _ hi

theorem extend_item (L : Slots t b) (x y : Labels (carrier w)) (a : V) (hi : i < n) :
    item ((domain L n).extend x y a) i = L.extend x y (item a i) :=
  push_item L _ _ _ _ hi

theorem bounded (h : Bounded L) (n : V) : Bounded (domain L n) := by
  obtain ⟨D,hd⟩ := h
  have ar : ℒₒᵣ-predicate[V] (fun n => ∃ R, ∀ x ∈ carrier w, ∀ a, Accepts L n x a → a ≤ R) := by
    have := accepts_def L
    apply Definable.exs
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ∈ ·)) <;> infer_instance
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel₃.comp (P := Accepts L) <;> infer_instance
    apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
  suffices ∃ R, ∀ x ∈ carrier w, ∀ a, Accepts L n x a → a ≤ R by
    obtain ⟨R,hR⟩ := this
    exact ⟨R,fun x => hR x x.property⟩
  refine Descent.induction ar ?_ ?_ n
  · refine ⟨0,fun _ _ a ha => ?_⟩
    exact ((tail_zero a).symm.trans ha.1).le
  intro j ih
  obtain ⟨R,hR⟩ := ih
  refine ⟨⟪R,D⟫,fun x hx a ha => ?_⟩
  obtain ⟨hu,hv⟩ := (accepts_next _ _ _ _).mp ha
  have lt := pair_le_pair (hR x hx _ hu) (hd ⟨x,hx⟩ _ hv)
  rwa [pair_unpair] at lt

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
