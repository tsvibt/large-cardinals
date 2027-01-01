module

public import Cardinals.Triples.LabelSlots

/-!
# Constructing a candidate from its data and strict future values

A family of labels at strict future slots, arithmetical in the two
indices and already in the earlier table, can be stored without any
size hypothesis on the family. The top and data are independent of
the storage of the array. Equality of the fields implies literal
equality of the codes.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


variable {w x S a c f y p : V} {k : V → V → V}

def Stores (w x a : V) (k : V → V → V) :=
  ∀ p, p ∈ slots a ↔ ∃ f y, Live w f x y ∧ (¬leq w y x) ∧ p = ⟪⟪f,y⟫,k f y⟫

theorem Stores.value (h : Stores w x a k) (e : ⟪p,c⟫ ∈ slots a) :
    c = k (π₁ p) (π₂ p) := by
  obtain ⟨f,y,_,_,eq⟩ := (h _).mp e
  have kp := congrArg pi₁ eq
  have kc := congrArg pi₂ eq
  simp only [pi₁_pair,pi₂_pair] at kp kc
  rw [kp,pi₁_pair,pi₂_pair]
  exact kc

theorem Stores.mapping (h : Stores w x a k) : IsMapping (slots a) := by
  intro p hp
  obtain ⟨c,hc⟩ := mem_domain_iff.mp hp
  exact ⟨c,hc,fun _ hd => (h.value hd).trans (h.value hc).symm⟩

theorem Stores.get (h : Stores w x a k) (live : Live w f x y) (high : ¬leq w y x) :
    jump w f x y a = k f y := by
  rw [jump,ite_eq_right high]
  exact h.mapping.zget_eq_of_mem ((h _).mpr ⟨f,y,live,high,rfl⟩)

theorem Stores.eq (h : Stores w x a k) (g : Stores w x c k)
    (top : π₁ a = π₁ c) (now : data a = data c) : a = c := by
  have future : slots a = slots c := mem_ext fun i => (h i).trans (g i).symm
  have rep (b : V) : ⟪π₁ b,data b,slots b⟫ = b := by rw [data,slots,pair_unpair,pair_unpair]
  exact (rep a).symm.trans (by rw [top,now,future,rep])

theorem duplicate {T : V} (h : Safe w S x a) (g : Safe w T x c)
    (top : π₁ a = π₁ c) (now : data a = data c)
    (same : ∀ f y, Live w f x y → (¬leq w y x) → jump w f x y a = jump w f x y c) :
    a = c := by
  apply Stores.eq (k := fun f y => jump w f x y a) (w := w) (x := x) h.2.1 _ top now
  intro p
  rw [g.2.1 p]
  apply exists_congr
  intro f
  apply exists_congr
  intro y
  apply and_congr_right
  intro live
  apply and_congr_right
  intro high
  rw [← same f y live high]

theorem pack (arith : ℒₒᵣ-function₂ k)
    (ready : ∀ f y, Live w f x y → (¬leq w y x) → ⟪y,k f y⟫ ∈ S)
    (top obs : V) : ∃ a, π₁ a = top ∧ data a = obs ∧ Stores w x a k ∧
      ∀ f y, Live w f x y → (¬leq w y x) → jump w f x y a = k f y := by
  have ar : ℒₒᵣ-predicate[V] (fun p =>
      ∃ f y, Live w f x y ∧ (¬leq w y x) ∧ p = ⟪⟪f,y⟫,k f y⟫) := by
    iterate 2 apply Definable.exs
    apply Definable.and
    · apply DefinableRel₄.comp (P := Live) <;> infer_instance
    apply Definable.and
    · apply Definable.not
      apply DefinableRel₃.comp (P := leq) <;> infer_instance
    apply DefinableRel.comp (P := Eq)
    · infer_instance
    apply DefinableFunction₂.comp (F := pair)
    · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
    apply DefinableFunction₂.comp (F := k) <;> infer_instance
  obtain ⟨G,graph⟩ := finite_part ar (⟪⟪square w,carrier w⟫,S⟫ + 1)
  have store : Stores w x ⟪top,obs,G⟫ k := by
    intro p
    simp only [slots,pi₂_pair]
    refine (graph p).trans ⟨And.right,fun claim => ⟨?_,claim⟩⟩
    obtain ⟨f,y,live,high,rfl⟩ := claim
    have bound := lt_of_mem_rng (ready f y live high)
    obtain ⟨n,u,_,eq⟩ := (mem_actions.mp live.1).2
    exact lt_succ_iff_le.mpr (pair_le_pair
      (pair_le_pair (eq.symm ▸ code_le w n u) (lt_of_mem live.2.1).le) bound.le)
  exact ⟨⟪top,obs,G⟫,by rw [pi₁_pair],by rw [data,pi₂_pair,pi₁_pair],store,fun _ _ => store.get⟩

end Cardinals.Triples.Code.Internal.LabelsPA
end
