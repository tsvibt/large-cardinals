module

public import Cardinals.GreedyWords.Cuts
public import Cardinals.GreedyWords.RankCode

/-! Restrict each rank jump to a whole closed prefix and apply finite extraction. -/

@[expose] public section

namespace Cardinals.GreedyWords
noncomputable section
open Set Ordinal Rank
universe u

namespace Rank
variable {δ topOrd θ η : Ordinal.{u}} {A : Set ZFSet.{u}} {j : Map A θ η}

/-- Mark all ordinals separately. This avoids any assumption about the
absoluteness of a particular ordinal formula for small rank segments. -/
def ordinals : Set ZFSet.{u} := range Ordinal.toZFSet

theorem restrict (read : Reads j ordinals) (hη : η < δ) (hδ : δ ≤ topOrd)
    (q : Iio topOrd) (hq : q.val < θ) :
    ∃ f : Iio topOrd → Iio topOrd, ∀ x ≤ q,
      Acts j x.val.toZFSet (f x).val.toZFSet ∧ (f x).val < δ := by
  have step (x : Iio topOrd) : ∃ y : Iio topOrd, x ≤ q →
      Acts j x.val.toZFSet y.val.toZFSet ∧ y.val < δ := by
    by_cases hx : x ≤ q
    · have a := acts_ord j (show x.val < θ from lt_of_le_of_lt hx hq)
      obtain ⟨b,e⟩ := (read a).mp ⟨x.val,rfl⟩
      rw [← e] at a
      have hb := a.target
      rw [rank_toZFSet] at hb
      exact ⟨⟨b,(hb.trans hη).trans_le hδ⟩, fun _ => ⟨a,hb.trans hη⟩⟩
    · exact ⟨x,fun h => (hx h).elim⟩
  exact Classical.axiomOfChoice step

end Rank

namespace Cuts
variable {m : ℕ} (D : Cuts.{u} m)

/-- The predicate and p are fixed before q. Only θ, η, j and f depend on q. -/
theorem sequences (ext : ∀ c, Extendibility (D.κ c)) : SequenceEmbeddings D.layout := by
  intro c H l hl
  obtain ⟨lo,hi⟩ := (D.color_eq_iff l c).mp hl
  obtain ⟨a,ha,la,all⟩ :=
    (ext c).cofinal (D.inaccessible c) (combine ordinals (data H)) hi
  let p : D.Letter := ⟨a,ha.trans_le (D.upper_le c)⟩
  refine ⟨p,(D.color_eq_iff p c).mpr ⟨lo.trans la.le,ha⟩,la,?_⟩
  intro q cq pq
  obtain ⟨θ,ht,qt,lim⟩ := room (D.inaccessible c) ((D.color_eq_iff q c).mp cq).2
  obtain ⟨η,he,j,read,fix,y,image,past⟩ := all θ ht (lt_trans pq qt) lim
  obtain ⟨ro,rd⟩ := read.split lim
  obtain ⟨f,hf⟩ := Rank.restrict ro he (D.upper_le c) q qt
  refine ⟨f,?_,(D.color_le_iff _ _).mpr (hf q le_rfl).2,?_,?_,?_⟩
  · intro x z xz zq
    exact toZFSet_mem_toZFSet_iff.mp
      ((((hf x (xz.le.trans zq)).1).mem (hf z zq).1).mp (toZFSet_mem_toZFSet_iff.mpr xz))
  · intro x hx
    exact Subtype.ext (toZFSet_injective
      ((hf x (hx.trans pq).le).1.unique (fix x.val hx)))
  · rw [image.unique (hf p pq.le).1] at past
    exact qt.trans (toZFSet_mem_toZFSet_iff.mp past)
  · intro s hs
    rw [← read_code H s, ← read_code H (s.map f)]
    exact rd (acts_code lim f s fun x hx => (hf x (hs x hx)).1)

theorem numbered (ext : ∀ c, Extendibility (D.κ c)) {d : ℕ} (P : Test d) (n : ℕ) :
    ∃ k ≤ bound m d n, Numbered m n P k :=
  (D.sequences ext).numbered D.sizes D.pos P n

theorem gw (ext : ∀ c, Extendibility (D.κ c)) : GW.{0} m :=
  gw_of_sequences (D.sequences ext) D.sizes D.pos

end Cuts

theorem gw_of_rank {m : ℕ} (hm : 0 < m) (κ : Fin m → Cardinal.{u}) (h : StrictMono κ)
    (hi : ∀ i, (κ i).IsInaccessible) (he : ∀ i, Extendibility (κ i)) : GW.{0} m :=
  (Cuts.mk hm κ h hi).gw he

theorem gw_all_of_rank (s : ∀ m, 0 < m → ∃ κ : Fin m → Cardinal.{u},
    StrictMono κ ∧ ∀ i, (κ i).IsInaccessible ∧ Extendibility (κ i)) : GWAll.{0} := by
  intro m hm
  obtain ⟨κ,h,hh⟩ := s m hm
  exact gw_of_rank hm κ h (fun i => (hh i).1) (fun i => (hh i).2)

end
end Cardinals.GreedyWords
