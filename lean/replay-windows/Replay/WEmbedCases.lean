module
public import Replay.WEmbedFull

@[expose] public section

/-! Consequences for the graph used in the large-cardinal sentence.
Absoluteness from the induced structure to the ambient membership
relation is used only for bounded properties on transitive sets. -/

set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W

variable {D : Type} {R : D → D → Prop} {a b j x y u v : D}

theorem induced_subset (ta : TransitiveSet R a) (p q : Points R a) :
    SubsetOf (induced R a) p q ↔ SubsetOf R p.val q.val := by
  constructor
  · exact fun h z hz => h ⟨z,ta _ p.property z hz⟩ hz
  exact fun h z hz => h z.val hz

theorem induced_transitive (ta : TransitiveSet R a) (p : Points R a) :
    TransitiveSet (induced R a) p ↔ TransitiveSet R p.val := by
  constructor
  · intro h z hz
    let t : Points R a := ⟨z,ta _ p.property _ hz⟩
    exact (induced_subset ta t p).mp (h t hz)
  exact fun h z hz => (induced_subset ta z p).mpr (h _ hz)

theorem induced_ordinal (ta : TransitiveSet R a) (p : Points R a) :
    Ordinal (induced R a) p ↔ Ordinal R p.val := by
  constructor
  · intro h
    refine ⟨(induced_transitive ta p).mp h.1,fun z hz => ?_⟩
    let t : Points R a := ⟨z,ta _ p.property _ hz⟩
    obtain ⟨tr,cmp⟩ := h.2 t hz
    refine ⟨(induced_transitive ta t).mp tr,fun w hw => ?_⟩
    rcases cmp ⟨w,ta _ p.property _ hw⟩ hw with lt|eq|gt
    · exact .inl lt
    · exact .inr (.inl (congrArg Subtype.val eq))
    exact .inr (.inr gt)
  intro h
  refine ⟨(induced_transitive ta p).mpr h.1,fun z hz => ?_⟩
  obtain ⟨tr,cmp⟩ := h.2 z.val hz
  refine ⟨(induced_transitive ta z).mpr tr,fun w hw => ?_⟩
  rcases cmp w.val hw with lt|eq|gt
  · exact .inl lt
  · exact .inr (.inl (Subtype.ext eq))
  exact .inr (.inr gt)

namespace Elementary
private def params {X : Type} (p q : X) (n : ℕ) := if n = 0 then p else q

variable (h : Elementary R j a b) (Z : Sets.Axioms R)
include h Z

private theorem transfer (hx : App R j x u) (hy : App R j y v) (f : Form) :
    f.eval (induced R a)
      (params ⟨x,h.1.1.dom hx⟩ ⟨y,h.1.1.dom hy⟩) ↔
    f.eval (induced R b)
      (params ⟨u,h.1.2 _ _ hx⟩ ⟨v,h.1.2 _ _ hy⟩) := by
  rw [h.preserves_of_axioms Z]
  have e {z w : D} (p : App R j z w) :
      h.1.atPoint ⟨z,h.1.1.dom p⟩ = ⟨w,h.1.2 _ _ p⟩ :=
    Subtype.ext (h.1.1.unique (h.1.atPoint_app _) p)
  simp only [Function.comp_def,params,apply_ite h.1.atPoint,e hx,e hy]
  rfl

theorem eq_iff (hx : App R j x u) (hy : App R j y v) : x = y ↔ u = v := by
  have e := h.transfer Z hx hy (.eq 0 1)
  simpa [Form.eval,params] using e

theorem mem_iff (hx : App R j x u) (hy : App R j y v) : R x y ↔ R u v :=
  h.transfer Z hx hy (.mem 0 1)

theorem subset_iff (ta : TransitiveSet R a) (tb : TransitiveSet R b)
    (hx : App R j x u) (hy : App R j y v) :
    SubsetOf R x y ↔ SubsetOf R u v := by
  have e := h.transfer Z hx hy (subset 0 1 2)
  rw [subset_eval _ _ (by decide) (by decide), subset_eval _ _ (by decide) (by decide),
    induced_subset ta,induced_subset tb] at e
  exact e

theorem ordinal_iff (ta : TransitiveSet R a) (tb : TransitiveSet R b)
    (hx : App R j x u) : Ordinal R x ↔ Ordinal R u := by
  have e := h.transfer Z hx hx (ordinal 0 1)
  rw [ordinal_eval _ _ (by decide), ordinal_eval _ _ (by decide),
    induced_ordinal ta,induced_ordinal tb] at e
  exact e

end Elementary
end Replay.Refutation.Hilbert.W
