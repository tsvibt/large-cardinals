module

public import Cardinals.Triples.Standard

/-! A primitive recursive numerical reduction of F to Q.

A successful answer w bounds the operation graph. The left unit law then
bounds every label by that same graph, including after cutting the carrier.
Keeping only the mark pairs below (n + w + 1)² gives an explicit bound on
the new witness. The estimate holds in every model of IΣ₁. -/

@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code
open IsMapping

section Bound
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {q : Bool} {g e s m n w : V}

/-- A set whose members are below t is coded by a number below 2^t. -/
theorem set_bound {a t : V} (h : ∀ i ∈ a, i < t) : a < Exp.exp t :=
  lt_of_le_of_lt (le_of_subset (show a ⊆ under t from
    fun i hi => mem_under_iff.mpr (h i hi))) (by simp [under])

theorem Valid.label_lt (h : Valid q g e s) (hg : g < w) (x : V) (hx : x ∈ s) :
    x < w :=
  lt_of_le_of_lt (le_trans (h.2.1 x hx).1.le (op_le g e x)) hg

/-- Truncate a mark graph without changing the first n lookups.
A malformed graph and a missing entry both have zero-default lookup. -/
theorem bounded_marks (h : ∀ i < n, zget m i < w) :
    ∃ u < Exp.exp ((n + w + 1)^2), ∀ i < n, zget u i = zget m i := by
  by_cases hm : IsMapping m
  · let t := (n + w + 1)^2
    let u := m ∩ under t
    have sub : u ⊆ m := fun _ hx => (mem_inter_iff.mp hx).1
    refine ⟨u, set_bound (fun _ hx => mem_under_iff.mp (mem_inter_iff.mp hx).2), ?_⟩
    intro i hi
    by_cases hd : i ∈ domain m
    · have b : ⟪i, zget m i⟫ < t :=
        lt_of_lt_of_le (pair_lt_pair hi (h i hi)) (pair_polybound n w)
      exact (hm.of_subset sub).zget_eq_of_mem
        (mem_inter_iff.mpr ⟨hm.zget_mem hd, mem_under_iff.mpr b⟩)
    · have miss : i ∉ domain u := by
        intro hu
        obtain ⟨y, hy⟩ := mem_domain_iff.mp hu
        exact hd (mem_domain_of_pair_mem (sub hy))
      rw [zget_prop_not (.inr miss), zget_prop_not (.inr hd)]
  · refine ⟨∅, set_bound (by simp), fun i _ => ?_⟩
    rw [zget_prop_not (.inl hm)]
    exact zget_prop_not (.inr (by simp))

/-- Uniform numerical bound for every valid table, independent of the
original encodings of its carrier and marks. -/
theorem Data.rebound (d : Data q g e s m n) (hg : g < w) :
    Check q n (Exp.exp ((n + w + 1)^2)) := by
  have label := d.1.label_lt hg
  have wle := le_trans (le_pair_right n w) (pair_polybound n w)
  have big := lt_of_le_of_lt wle (lt_exp _)
  have hb : ∀ i < n, zget m i < w := fun i hi => label _ (d.2.1.1 i hi).1
  obtain ⟨u, hu, eq⟩ := bounded_marks hb
  refine ⟨g, lt_trans hg big, e, lt_trans (label e d.1.1) big, s,
    set_bound (fun x hx => lt_of_lt_of_le (label x hx) wle), u, hu, ?_⟩
  exact (d.1.rep.data (p := d.2.1.read) (m := u) (fun i => eq i i.property)).mpr d.spec

theorem cut_bounded (n w : V) (h : Check true (more n) w) :
    Check false n (Exp.exp ((n + w + 1)^2)) := by
  obtain ⟨_, hg, _, _, _, _, _, _, d⟩ := h
  obtain ⟨_, _, cut⟩ := Data.reduce d
  exact cut.rebound hg

end Bound

/-- One Q query at n + 3. A witness is a strict upper bound on all four
codes, so exponentiating the graph bound directly supplies the F answer. -/
def reduction : Problem.Reduction (problem false) (problem true) where
  ask n := n + 3
  decode n w := 2 ^ ((n + w + 1)^2)
  ask_pr := by primrec
  decode_pr := by
    apply Primrec₂.uncurry.mp
    unfold Function.uncurry
    primrec
  correct n w h := by
    change Check false n (2 ^ ((n + w + 1)^2))
    rw [← exp_nat_eq_two_pow]
    exact cut_bounded n w h

end Cardinals.Triples.Code
