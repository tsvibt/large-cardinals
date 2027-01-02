module
public import ReplaySteel.RankEmbedding

@[expose] public section

/-! The image of a rank need not be an ambient rank. We need only the
part of that rank already present in the transitive target. -/
open FirstOrder FirstOrder.Language SetModel Replay.Refutation.Hilbert
namespace ReplaySteel.Transfer
variable {V : Type} [L.Structure V] [IsZFC V] {t κ N j a A : V}

structure High (t κ N j : V) : Prop where
  lim : IsLim t
  large : omega ∈ t
  below : κ ∈ t
  trans : IsTrans N
  emb : SetEmb j (Vs t) N

namespace High
variable (h : High t κ N j)
include h

theorem image_ord {i : V} (hi : i ∈ t) : IsOrd (app j i) := by
  have := isZT_Vs h.lim h.large
  have := IsZT.of_emb h.emb.emb
  exact (h.emb.iff_of (P := fun c : Fin 1 → V => IsOrd (c 0))
    (PM := fun c => IsOrd (c 0)) (PN := fun c => IsOrd (c 0))
    (by unfold IsOrd; prove_same)
    (fun _ => (setEmb (isTrans_Vs h.lim.1)).isOrd_iff.symm)
    (fun _ => (setEmb h.trans).isOrd_iff.symm)
    ![i] (by simpa using ord_mem_Vs h.lim hi)).2 (h.lim.1.mem hi)

private theorem hierarchy_mem : lam (succ κ) Vs ∈ Vs t := by
  have hsκ := h.lim.2.2 κ h.below
  have ho := h.lim.1.mem hsκ
  refine isTrans_mem_Vs h.lim ?_ (prod_mem_Vs h.lim (ord_mem_Vs h.lim hsκ)
    (power_mem_Vs h.lim (Vs_mem_Vs h.lim hsκ)))
  intro p hp
  obtain ⟨β,hβ,rfl⟩ := (mem_lam).1 hp
  exact opair_mem_prod.2 ⟨hβ,mem_power.2 (Vs_mono (ho.mem hβ) ho (ho.1 _ hβ))⟩

/-- The transported closure condition quantifies over subsets in N. -/
private theorem step {i k x : V} (hi : i ∈ app j (succ κ)) (hk : k ∈ i)
    (hx : x ∈ N) (hs : x ⊆ app (app j (lam (succ κ) Vs)) k) :
    x ∈ app (app j (lam (succ κ) Vs)) i := by
  have := isZT_Vs h.lim h.large
  have := IsZT.of_emb h.emb.emb
  have ht := isTrans_Vs h.lim.1
  have hsκ := h.lim.2.2 κ h.below
  have ho := h.lim.1.mem hsκ
  let d : setSub (Vs t) := ⟨_,ord_mem_Vs h.lim hsκ⟩
  have hw := h.hierarchy_mem
  let w : setSub (Vs t) := ⟨_,hw⟩
  have law : DP2 (fun c : Fin 2 → setSub (Vs t) =>
      ∀ i, i ∈ c 0 → ∀ k, k ∈ i → ∀ x, x ⊆ app (c 1) k → x ∈ app (c 1) i)
    (fun c : Fin 2 → setSub N =>
      ∀ i, i ∈ c 0 → ∀ k, k ∈ i → ∀ x, x ⊆ app (c 1) k → x ∈ app (c 1) i) := by
    unfold SetModel.app ran
    prove_same
  have key := (law.map h.emb.emb ![d,w]).2
  have source : ∀ i, i ∈ d → ∀ k, k ∈ i → ∀ x, x ⊆ app w k → x ∈ app w i := by
    intro i hi k hk y hy
    have hi' : (i : V) ∈ succ κ := SetModel.coe_mem_coe.2 hi
    have hk' := SetModel.coe_mem_coe.2 hk
    have e := (setEmb ht).subset_iff.2 hy
    rw [(setEmb ht).map_app] at e
    change (y : V) ⊆ app (lam (succ κ) Vs) (k : V) at e
    rw [app_lam (ho.trans hk' hi')] at e
    rw [← (setEmb ht).mem_iff, (setEmb ht).map_app]
    change (y : V) ∈ app (lam (succ κ) Vs) (i : V)
    rw [app_lam hi']
    exact mem_Vs'.2 ⟨_,hk',e⟩
  let I : setSub N := ⟨i,h.trans _ (h.emb.func.app_mem d.property) _ hi⟩
  let K : setSub N := ⟨k,h.trans _ I.property _ hk⟩
  let X : setSub N := ⟨x,hx⟩
  have H : X ⊆ app (h.emb.emb w) K := by
    rw [← (setEmb h.trans).subset_iff, (setEmb h.trans).map_app]
    exact hs
  have H' : X ∈ app (h.emb.emb w) I :=
    key source I (SetModel.coe_mem_coe.1 hi) K (SetModel.coe_mem_coe.1 hk) X H
  rw [← (setEmb h.trans).mem_iff, (setEmb h.trans).map_app] at H'
  exact H'

theorem image (ha : IsOrd a) (haj : a ∈ app j κ) (hN : Vs a ⊆ N) :
    Vs a ⊆ app j (Vs κ) := by
  have := isZT_Vs h.lim h.large
  have ht := isTrans_Vs h.lim.1
  have hsκ := h.lim.2.2 κ h.below
  have hκ : κ ∈ succ κ := mem_succ.2 (.inr rfl)
  have hw := h.hierarchy_mem
  have hm := (h.emb.map_app ht h.trans hw (ord_mem_Vs h.lim h.below)).2
  rw [app_lam hκ] at hm
  have hk := (h.emb.mem_iff (ord_mem_Vs h.lim h.below) (ord_mem_Vs h.lim hsκ)).2 hκ
  have hjo := h.image_ord hsκ
  have aux (i : V) (hio : IsOrd i) (hi : i ∈ app j (succ κ)) :
      ∀ x, x ∈ N → x ∈ Vs i → x ∈ app (app j (lam (succ κ) Vs)) i := by
    refine IsOrd.induction (P := fun i => i ∈ app j (succ κ) →
      ∀ x, x ∈ N → x ∈ Vs i → x ∈ app (app j (lam (succ κ) Vs)) i)
      (fun i _ ih hi x hx hxi => ?_) hio (by prove_def) hi
    obtain ⟨k,hki,hs⟩ := mem_Vs'.1 hxi
    exact h.step hi hki hx fun y hy => ih k hki (hjo.trans hki hi) y
      (h.trans x hx y hy) (hs y hy)
  rw [hm]
  exact fun x hx => aux _ (hjo.mem hk) hk x (hN x hx)
    (Vs_mono ha (hjo.mem hk) ((hjo.mem hk).1 _ haj) x hx)

theorem agreement (ha : IsOrd a) (haj : a ∈ app j κ) (hN : Vs a ⊆ N)
    (hA : A ∈ Vs t) (hg : W.AgreesOn rel j A (Vs a)) :
    app j (A ∩ Vs κ) ∩ Vs a = A ∩ Vs a := by
  obtain ⟨B,hB,he⟩ := hg
  rw [(h.emb.func.opair_mem_iff hA).1 (graph_iff.1 hB)] at he
  have := isZT_Vs h.lim h.large
  have := IsZT.of_emb h.emb.emb
  have eq : app j (A ∩ Vs κ) = app j A ∩ app j (Vs κ) :=
    (h.emb.map_of (F := fun c : Fin 2 → V => c 0 ∩ c 1)
      (FM := fun c => c 0 ∩ c 1) (FN := fun c => c 0 ∩ c 1) (by prove_same)
      (fun c => (setEmb (isTrans_Vs h.lim.1)).map_inter _ _)
      (fun c => (setEmb h.trans).map_inter _ _) ![A,Vs κ]
      (by simp [Fin.forall_fin_two,hA,Vs_mem_Vs h.lim h.below])).2
  rw [eq]
  refine SetModel.ext fun x => ?_
  rw [mem_inter,mem_inter,mem_inter]
  exact and_congr_left fun hx => (and_iff_left (h.image ha haj hN x hx)).trans (he x hx).symm

end High
end ReplaySteel.Transfer
