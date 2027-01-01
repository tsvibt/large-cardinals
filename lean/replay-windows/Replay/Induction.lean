module
public import Replay.Comprehension

@[expose] public section

/-! Set induction on the very cut that carries the games. The metatheory
does not induct over nonstandard indices. It names the first missing bit. -/
set_option autoImplicit false
open Filter
namespace Replay.Product.Family
open Lower Upper
noncomputable section
variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}

def origin (G : Family d) : G.Tick := stamp G.num root

theorem origin_eq (G : Family d) : ∀ᶠ i in U, coord G.origin i = 0 := by
  apply (coord_stamp G.num root).mono
  exact fun _ h => h.trans (by simp [num,root,eval,op])

theorem least (x : G.Tick) : G.origin ≤ x :=
  loc_le.mpr (G.origin_eq.mono fun _ h => h.le.trans (Nat.zero_le _))

def beginning (hc : G.Cut I) : Subtype I :=
  ⟨G.origin,hc.2.2.1 _ _ hc.1 (least _)⟩

theorem previous (h : Rich G) (hc : G.Cut I) (x : Subtype I)
    (hx : x ≠ beginning hc) : ∃ y, nextTime h hc y = x := by
  have hx' : G.origin < x.val :=
    lt_of_le_of_ne (least _) (fun e => hx (Subtype.ext e.symm))
  let y := stamp G.num (.app 16 [rep x.val])
  have hy : ∀ᶠ i in U, coord y i = coord x.val i - 1 :=
    (coord_stamp G.num _).mono fun _ e => e.trans (h.pred _ _)
  have le : y ≤ x.val :=
    loc_le.mpr (hy.mono fun _ h => h.le.trans (Nat.sub_le _ _))
  have he : ∀ᶠ i in U, coord (successor y) i = coord x.val i := by
    apply ((loc_lt.mp hx').and (hy.and (successor_eq h y))).mono
    rintro i ⟨hi,he,hs⟩
    omega
  exact ⟨⟨y,hc.2.2.1 _ _ x.property le⟩,Subtype.ext
    (le_antisymm (loc_le.mpr (he.mono fun _ e => e.le))
      (loc_le.mpr (he.mono fun _ e => e.ge)))⟩

theorem first_missing (h : Rich G) (hc : G.Cut I) (v : Domain I)
    (x : Subtype I) (hx : v.val x ≠ true) :
    ∃ j : Subtype I, v.val j ≠ true ∧ ∀ t, v.val t ≠ true → j ≤ t := by
  obtain ⟨w,rfl⟩ := embed_onto I v
  let z : Name := .app 15 []
  let j := stamp G.num (.app 9 [w,z])
  have hj : ∀ᶠ i in U, coord j i = firstDiff (G.word w i) (G.word z i) :=
    (coord_stamp G.num _).mono fun _ e => e.trans (h.diff _ _ _)
  have minimal (t : Subtype I) (ht : (embed I w).val t ≠ true) :
      j ≤ t.val ∧ G.digit w j ≠ true := by
    have hf : ∀ᶠ i in U, coord j i ≤ coord t.val i ∧ G.digit w j ≠ true := by
      apply (hj.and ((inside hc t).and ((G.digit_eq w t.val).and (G.digit_eq w j)))).mono
      rintro i ⟨he,hi,hw,hd⟩
      have ones (l : ℕ) (hl : l < G.size i) : readBit (G.word z i) l = true := by
        simp [readBit,hl,z,h.ones]
      have hn : readBit (G.word w i) (coord t.val i) ≠ readBit (G.word z i) (coord t.val i) := by
        rw [ones _ hi,hw]
        exact ht
      obtain ⟨le,ne⟩ := firstDiff_spec hn
      rw [← he] at le ne
      rw [hd,ones _ (lt_of_le_of_lt le hi)] at ne
      exact ⟨le,ne⟩
    obtain ⟨_,_,hm⟩ := hf.exists
    exact ⟨loc_le.mpr (hf.mono fun _ e => e.1),hm⟩
  obtain ⟨le,hm⟩ := minimal x hx
  exact ⟨⟨j,hc.2.2.1 _ _ x.property le⟩,hm,fun t ht => (minimal t ht).1⟩

theorem set_induction (h : Rich G) (hc : G.Cut I) (w : Domain I)
    (h0 : w.val (beginning hc) = true)
    (step : ∀ t, w.val t = true → w.val (nextTime h hc t) = true) :
    ∀ t, w.val t = true := by
  intro t
  by_contra hf
  obtain ⟨j,hj,hmin⟩ := first_missing h hc w t hf
  obtain ⟨y,rfl⟩ := previous h hc j (by rintro rfl; exact hj h0)
  apply hj
  apply step
  by_contra hy
  exact not_le_of_gt (next_lt h hc y) (hmin y hy)

theorem formula_induction (h : Rich G) (hc : G.Cut I)
    (det : ∀ p, ∃ a, Won (I := I) p (G.side a) (respond a)) (ψ : Subtype I → Prop)
    (hp : Compiles h hc ψ) (h0 : ψ (beginning hc))
    (step : ∀ t, ψ t → ψ (nextTime h hc t)) : ∀ t, ψ t := by
  obtain ⟨w,hw⟩ := comprehension h hc det ψ hp
  have ha := set_induction h hc w ((hw _).mpr h0)
    (fun t ht => (hw _).mpr (step t ((hw _).mp ht)))
  exact fun t => (hw _).mp (ha t)

end
end Replay.Product.Family
