module

public import Cardinals.Triples.LabelAssembly

/-!
# Admission by descending time inside PA

Neither the test nor the premise about the source presupposes the
existence of a label at the current time. Realizers of images are
available only at strictly later times.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


namespace Source

variable (P : Source V) (d : Filter V) {w x h a : V}

def Checks (d : Filter V) (w : V) :=
  ∀ x h a, P.ok x h → P.represents w x h a → Safe w (d.prior w x a) x a →
    (∀ f y, Live w f x y → (¬leq w y x) → P.good d w y (P.move f h) (jump w f x y a)) →
    (∀ i ∈ data a, i ≤ cap (size w (d.prior w x a))) ∧ d.test w (d.prior w x a) x a

variable (t : Valid false (graph w) (unit w) (carrier w))
    {b : Labels (carrier w)} (hb : b.val = base w)
include t hb

theorem accept (r : P.Laws w) (check : P.Checks d w)
    (ok : P.ok x h) (u : P.Built d w x h a) : P.good d w x h a := by
  have real := P.realization d t hb r ok u
  have safe := P.safe d t hb r ok u
  have small := (check _ _ _ ok real safe (fun _ _ => P.future d u)).1
  have top := P.legal d r ok u
  simp only [Legal,key,pi₁_pair,pi₂_pair] at top
  refine ⟨(d.valid_iff _ _ _).mpr ⟨top.1,top.2,⟨small,slot_bound safe⟩,?_⟩,real⟩
  intro y hy eq
  have uy := P.peer d t hb r ok u hy eq
  have oy := (r.peer ok hy eq).1
  have sy := P.safe d t hb r oy uy
  have test := (check _ _ _ oy (P.realization d t hb r oy uy) sy
    (fun _ _ => P.future d uy)).2
  have same : rank w ⟪x,a⟫ = rank w ⟪y,a⟫ := by
    apply lower_same t (P.legal d r ok u) (P.legal d r oy uy)
    · simpa only [key,pi₁_pair] using eq
    simp only [key,pi₁_pair,pi₂_pair]
  have e : d.prior w x a = d.prior w y a := by unfold Filter.prior; rw [same]
  rw [e]
  exact ⟨sy,test⟩

theorem assemble
    (earlier : ∀ f y, Live w f x y → (¬leq w y x) → ∃ a, P.good d w y (P.move f h) a) :
    ∃ a, P.Built d w x h a := by
  have := P.index_def d t hb
  have := P.move_def
  have ar : ℒₒᵣ-function₂[V] (fun f y => P.index d w y (P.move f h)) := by
    apply DefinableFunction₂.comp (F := P.index d w)
    · infer_instance
    apply DefinableFunction₂.comp (F := P.move) <;> infer_instance
  obtain ⟨a,top,obs,store,_⟩ := pack (w := w) (x := x) (S := d.scheme.table w) ar
    (fun f y l high => (P.chosen d (earlier f y l high)).1) (π₁ (P.view x h)) (π₂ (P.view x h))
  exact ⟨a,by rw [present,top,obs,pair_unpair],store,earlier⟩

theorem admit (r : P.Laws w) (check : P.Checks d w) (ok : P.ok x h) :
    P.good d w x h (P.index d w x h) := by
  have := P.ok_def
  have := P.good_def d w
  have ar : ℒₒᵣ-predicate[V] (fun n => ∀ x h, lower w ⟪x,x⟫ < n →
      P.ok x h → ∃ a, P.good d w x h a) := by
    apply Definable.all
    apply Definable.all
    apply Definable.imp
    · apply DefinableRel.comp (P := (· < ·))
      · apply DefinableFunction₂.comp (F := lower)
        · infer_instance
        apply DefinableFunction₂.comp (F := pair) <;> infer_instance
      infer_instance
    apply Definable.imp
    · apply DefinableRel.comp (P := P.ok) <;> infer_instance
    apply Definable.exs
    apply DefinableRel₃.comp (P := P.good d w) <;> infer_instance
  have ind := Descent.induction ar (by simp) (by
    intro n ih x h lt ready
    have hx := (r.legal ready).1
    have future : ∀ f y, Live w f x y → (¬leq w y x) → ∃ a, P.good d w y (P.move f h) a := by
      intro f y l high
      have small : lower w ⟪y,y⟫ < lower w ⟪x,x⟫ := by
        apply lower_lt t
        · simp only [Legal,pi₁_pair,pi₂_pair]
          exact ⟨l.2.1,l.2.1⟩
        · simp only [Legal,pi₁_pair,pi₂_pair]
          exact ⟨hx,hx⟩
        left
        simpa only [pi₁_pair] using high
      exact ih _ _ (small.trans_le (lt_succ_iff_le.mp lt)) (r.image ready l)
    obtain ⟨a,u⟩ := P.assemble d t hb (h := h) future
    exact ⟨a,P.accept d t hb r check ready u⟩)
  exact P.chosen d (ind _ x h (lt_add_one _) ok)

/-- The decoded index moves to exactly the index of the image source. -/
theorem index_jump {f y : V} (r : P.Laws w) (check : P.Checks d w)
    (ok : P.ok x h) (l : Live w f x y) :
    jump w f x y (P.index d w x h) = P.index d w y (P.move f h) :=
  P.unique d t hb (P.good_jump d t hb r ok (P.admit d t hb r check ok) l)
    (P.admit d t hb r check (r.image ok l))

end Source

end Cardinals.Triples.Code.Internal.LabelsPA
end
