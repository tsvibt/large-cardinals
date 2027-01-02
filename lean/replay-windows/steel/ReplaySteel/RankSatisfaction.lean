module
public import ReplaySteel.RankClauses

@[expose] public section

/-! Upgrade the restriction to SetModel's internal elementarity. -/
open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Transfer
variable {V : Type} [L.Structure V] [IsZFC V] {A κ a t N j X : V}

private theorem malformed {c : V}
    (he : ¬ ∃ i k, c = opair ∅ (opair i k))
    (hm : ¬ ∃ i k, c = opair (succ ∅) (opair i k))
    (hi : ¬ ∃ b d, c = opair (succ (succ ∅)) (opair b d))
    (hu : ¬ ∃ b, c = opair (succ (succ (succ ∅))) b) (Y : V) : Sat Y c = ∅ := by
  refine eq_empty_iff.2 fun s hs => ?_
  rw [Sat,recT_eq,mem_sep,SatStep] at hs
  rcases hs.2 with ⟨i,k,e,_⟩|⟨i,k,e,_⟩|⟨b,d,e,_⟩|⟨b,e,_⟩
  · exact he ⟨i,k,e⟩
  · exact hm ⟨i,k,e⟩
  · exact hi ⟨b,d,e⟩
  exact hu ⟨b,e⟩

variable (h : StrongEmb A κ a t N j) (hX : X ∈ Vs t)
include h hX

/-- Only assignments in both sets are needed. Closure under snoc in
the image follows from the transported universal clause. -/
theorem sat_image {c : V} (hc : c ∈ Vs (omega : V)) :
    ∀ s, s ∈ app j (FinSeq X) → s ∈ FinSeq (app j X) →
      (s ∈ app j (Sat X c) ↔ s ∈ Sat (app j X) c) := by
  have hv := isTrans_Vs (isOrd_omega (V := V))
  have hf : Vs (omega : V) ⊆ Vs κ := Vs_mono isOrd_omega h.lim.1 h.omega_sub
  refine tc_induction (P := fun c => c ∈ Vs (omega : V) →
    ∀ s, s ∈ app j (FinSeq X) → s ∈ FinSeq (app j X) →
      (s ∈ app j (Sat X c) ↔ s ∈ Sat (app j X) c))
    (fun c ih hc s hs hs' => ?_) c (by prove_def) hc
  have sub := tc_subset hv (hv c hc)
  by_cases he : ∃ i k, c = opair ∅ (opair i k)
  · obtain ⟨i,k,rfl⟩ := he
    have hi := hf i (sub i mem_tc_opair_left)
    have hk := hf k (sub k mem_tc_opair_right)
    rw [(atom_map h hX (h.mem_of_mem hi) (h.mem_of_mem hk) s hs).1,
      h.app_eq_self hi,h.app_eq_self hk,mem_Sat_eq hs']
  by_cases hm : ∃ i k, c = opair (succ ∅) (opair i k)
  · obtain ⟨i,k,rfl⟩ := hm
    have hi := hf i (sub i mem_tc_opair_left)
    have hk := hf k (sub k mem_tc_opair_right)
    rw [(atom_map h hX (h.mem_of_mem hi) (h.mem_of_mem hk) s hs).2,
      h.app_eq_self hi,h.app_eq_self hk,mem_Sat_mem hs']
  by_cases hi : ∃ b d, c = opair (succ (succ ∅)) (opair b d)
  · obtain ⟨b,d,rfl⟩ := hi
    rw [imp_map h hX b d s hs,mem_Sat_imp hs']
    exact imp_congr (ih b mem_tc_opair_left (sub b mem_tc_opair_left) _ hs hs')
      (ih d mem_tc_opair_right (sub d mem_tc_opair_right) _ hs hs')
  by_cases hu : ∃ b, c = opair (succ (succ (succ ∅))) b
  · obtain ⟨b,rfl⟩ := hu
    obtain ⟨closed,e⟩ := all_map h hX b s hs
    rw [e,mem_Sat_all hs']
    exact forall_congr' fun x => imp_congr_right fun hx =>
      ih b mem_tc_opair (sub b mem_tc_opair) _ (closed x hx) (snoc_mem_FinSeq hs' hx)
  have := h.isZT
  rw [malformed he hm hi hu,malformed he hm hi hu,h.emb.map_empty h.isTrans_Vs h.trans]

private theorem map_seq {s : V} (hs : s ∈ FinSeq X) :
    app j s ∈ FinSeq (app j X) ∧ app j s = SetModel.cmp (lam X (app j)) s := by
  have := h.isZT
  obtain ⟨n,hn,g⟩ := mem_FinSeq.1 hs
  have sn := h.isTrans_Vs _ (finSeq_mem h hX) s hs
  have hnκ := h.omega_sub n hn
  have ht := h.card.1.1
  have hnV := ord_mem_Vs ht (ht.1.trans hnκ h.κ_mem)
  have gj := map_func h sn hnV hX g
  rw [h.crit.1 n hnκ] at gj
  refine ⟨mem_FinSeq.2 ⟨n,hn,gj⟩,?_⟩
  rw [SetModel.cmp,g.dom_eq]
  refine IsFn.ext gj.isFn (isFn_lam _) fun i hi => ?_
  have e := (h.emb.map_app h.isTrans_Vs h.trans sn (h.isTrans_Vs _ hnV i hi)).2
  rw [h.crit.1 i (h.lim.1.trans hi hnκ)] at e
  rw [app_lam hi, app_lam (g.app_mem hi),e]

/-- Internal elementarity on every member of the high domain, for
all hereditarily finite codes and all internally finite assignments. -/
theorem restrict_elementary : IsElemEmb (lam X (app j)) X (app j X) := by
  refine ⟨(h.emb.restrict h.isTrans_Vs h.trans hX).func,fun c hc s hs => ?_⟩
  have hF := finSeq_mem h hX
  have hst := h.isTrans_Vs _ hF _ hs
  obtain ⟨hs',e⟩ := map_seq h hX hs
  rw [← e, ← sat_image h hX hc _ ((h.emb.mem_iff hst hF).2 hs) hs',
    h.emb.mem_iff hst (sat_mem h hX c)]

end ReplaySteel.Transfer
