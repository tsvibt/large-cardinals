module

public import Cardinals.GreedyWords.CardinalUpper
public import Cardinals.GreedyWords.FamilyJump

/-! The forward implication needed in §4 and the resulting finite theorems. -/

@[expose] public section
namespace Cardinals.GreedyWords
open Rank Ordinal ZFSet
universe u

/-- If every p has a bad source height, name those heights indirectly
via rigid intervals. A Vopěnka pair then jumps past its own bad height. -/
theorem Vopenka.extendibility {κ : Cardinal.{u}} (h : Vopenka κ) : Extendibility κ := by
  intro A
  by_contra! bad
  have fails (p : Index κ) : ∃ t : Index κ, ∃ hp : p < t,
      ∀ η < κ.ord, ∀ j : Map A t.val η,
        (∀ x : Ordinal.{u}, ∀ hx : x < p.val,
          (j (ord A (hx.trans hp))).val = x.toZFSet) →
        t.val.toZFSet ∉ (j (ord A hp)).val := by
    obtain ⟨t,hp,ht,no⟩ := bad p.val p.property
    exact ⟨⟨t,ht⟩,hp,no⟩
  choose q up fail using fails
  obtain ⟨D⟩ := Caps.exists_caps h.inaccessible q
  obtain ⟨i,j,ne,⟨e⟩⟩ := Family.get D A h
  obtain ⟨p,pi,moved,fix⟩ := e.critical up ne
  have ht := (D.above p).trans_le ((D.mono pi).trans (D.le_height i))
  have past := e.jump h.inaccessible up pi moved
  have hp : p.val < (q p).val := up p
  apply fail p (e.move (q p).val) ((e.target ht).trans (D.height_lt h.inaccessible j))
    (e.restrict ht)
  · intro x hx
    change e.J x.toZFSet = _
    rw [← e.moves_ord (hx.trans (hp.trans ht)), fix x hx]
  · change (q p).val.toZFSet ∈ e.J p.val.toZFSet
    rw [← e.moves_ord (hp.trans ht)]
    exact toZFSet_mem_toZFSet_iff.mpr past

variable {m : ℕ}

/-- Expose the precise bridge used by the finite reduction. -/
theorem gw_of_bridge (bridge : ∀ δ : Cardinal.{u}, Vopenka δ → Extendibility δ)
    (hm : 0 < m) (κ : Fin m → Cardinal.{u}) (h : StrictMono κ)
    (hv : ∀ i, Vopenka (κ i)) : GW.{0} m :=
  gw_of_rank hm κ h (fun i => (hv i).inaccessible) (fun i => bridge _ (hv i))

theorem gw_of_vopenka (hm : 0 < m) (κ : Fin m → Cardinal.{u}) (h : StrictMono κ)
    (hv : ∀ i, Vopenka (κ i)) : GW.{0} m :=
  gw_of_bridge (fun _ => Vopenka.extendibility) hm κ h hv

theorem numbered_of_vopenka (hm : 0 < m) (κ : Fin m → Cardinal.{u}) (h : StrictMono κ)
    (hv : ∀ i, Vopenka (κ i)) {d : ℕ} (P : Test d) (n : ℕ) :
    ∃ k ≤ bound m d n, Numbered m n P k :=
  (Cuts.mk hm κ h (fun i => (hv i).inaccessible)).numbered
    (fun i => (hv i).extendibility) P n

theorem gw_all_of_vopenka (s : ∀ m, 0 < m → ∃ κ : Fin m → Cardinal.{u},
    StrictMono κ ∧ ∀ i, Vopenka (κ i)) : GWAll.{0} := by
  intro m hm
  obtain ⟨κ,h,hv⟩ := s m hm
  exact gw_of_vopenka hm κ h hv

end Cardinals.GreedyWords
