module
public import ReplaySteel.RankStrong

@[expose] public section

/-! Absolute statements about assignments. The high models satisfy ZT,
so we spell out the snoc operation using only Zermelo operations. -/
open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Transfer

private noncomputable def push {U : Type} [L.Structure U] [IsZT U] (s x : U) :=
  s ∪ upair (opair (dom s) x) (opair (dom s) x)

private def allLaw {U : Type} [L.Structure U] [IsZT U] (c : Fin 4 → U) :=
  ∀ s, s ∈ c 0 → (∀ x, x ∈ c 1 → push s x ∈ c 0) ∧
    (s ∈ c 2 ↔ ∀ x, x ∈ c 1 → push s x ∈ c 3)

private def atomLaw {U : Type} [L.Structure U] [IsZT U] (c : Fin 5 → U) :=
  ∀ s, s ∈ c 0 → (s ∈ c 1 ↔ app s (c 3) = app s (c 4)) ∧
    (s ∈ c 2 ↔ app s (c 3) ∈ app s (c 4))

variable {V : Type} [L.Structure V] [IsZFC V] {M : V}

private theorem all_abs (h : SetModel.IsTrans M) [IsZT (setSub M)] (c : Fin 4 → setSub M) :
    allLaw c ↔ allLaw (fun i => (c i : V)) := by
  let e := setEmb h
  change allLaw c ↔ allLaw (fun i => e (c i))
  unfold allLaw
  rw [e.forall_mem]
  refine forall_congr' fun s => imp_congr_right fun _ => ?_
  rw [e.forall_mem, e.forall_mem]
  simp only [push, ← e.map_union, ← e.map_upair, ← e.map_opair, ← e.map_dom, e.mem_iff]

private theorem atom_abs (h : SetModel.IsTrans M) [IsZT (setSub M)] (c : Fin 5 → setSub M) :
    atomLaw c ↔ atomLaw (fun i => (c i : V)) := by
  let e := setEmb h
  change atomLaw c ↔ atomLaw (fun i => e (c i))
  unfold atomLaw
  rw [e.forall_mem]
  simp only [← e.map_app,e.eq_iff,e.mem_iff]

variable {A κ a t N j X : V} (h : StrongEmb A κ a t N j) (hX : X ∈ Vs t)
include h hX

theorem finSeq_mem : FinSeq X ∈ Vs t := by
  have hl := h.card.1.1
  refine isTrans_mem_Vs hl ?_ (power_mem_Vs hl (prod_mem_Vs hl
    (ord_mem_Vs hl h.card.2.1) hX))
  intro s hs
  obtain ⟨n,hn,hf⟩ := mem_FinSeq.1 hs
  refine mem_power.2 fun p hp => ?_
  obtain ⟨i,x,hi,hx,rfl⟩ := mem_prod.1 (hf.1 _ hp)
  exact opair_mem_prod.2 ⟨isOrd_omega.trans hi hn,hx⟩

theorem sat_mem (c : V) : Sat X c ∈ Vs t :=
  isTrans_mem_Vs h.card.1.1 (Sat_subset _ _) (finSeq_mem h hX)

theorem all_map (b : V) :
    ∀ s, s ∈ app j (FinSeq X) → (∀ x, x ∈ app j X → snoc s x ∈ app j (FinSeq X)) ∧
      (s ∈ app j (Sat X (opair (succ (succ (succ ∅))) b)) ↔
        ∀ x, x ∈ app j X → snoc s x ∈ app j (Sat X b)) := by
  have := h.isZT
  have := h.isZT'
  exact (h.emb.iff_of (P := allLaw) (PM := allLaw) (PN := allLaw)
    (by unfold allLaw push dom opair; prove_same) (all_abs h.isTrans_Vs) (all_abs h.trans)
    ![FinSeq X,X,Sat X (opair (succ (succ (succ ∅))) b),Sat X b]
    (by simp [Fin.forall_fin_succ,hX,finSeq_mem h hX,sat_mem h hX])).2
    fun _ hs => ⟨fun _ hx => snoc_mem_FinSeq hs hx,mem_Sat_all hs⟩

theorem atom_map {i k : V} (hi : i ∈ Vs t) (hk : k ∈ Vs t) :
    ∀ s, s ∈ app j (FinSeq X) →
      (s ∈ app j (Sat X (opair ∅ (opair i k))) ↔ app s (app j i) = app s (app j k)) ∧
      (s ∈ app j (Sat X (opair (succ ∅) (opair i k))) ↔ app s (app j i) ∈ app s (app j k)) := by
  have := h.isZT
  have := h.isZT'
  exact (h.emb.iff_of (P := atomLaw) (PM := atomLaw) (PN := atomLaw)
    (by unfold atomLaw SetModel.app ran; prove_same) (atom_abs h.isTrans_Vs) (atom_abs h.trans)
    ![FinSeq X,Sat X (opair ∅ (opair i k)),Sat X (opair (succ ∅) (opair i k)),i,k]
    (by simp [Fin.forall_fin_succ,hi,hk,finSeq_mem h hX,sat_mem h hX])).2
    fun _ hs => ⟨mem_Sat_eq hs,mem_Sat_mem hs⟩

theorem imp_map (b d : V) :
    ∀ s, s ∈ app j (FinSeq X) →
      (s ∈ app j (Sat X (opair (succ (succ ∅)) (opair b d))) ↔
        (s ∈ app j (Sat X b) → s ∈ app j (Sat X d))) :=
  (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c =>
    ∀ s, s ∈ c 0 → (s ∈ c 1 ↔ (s ∈ c 2 → s ∈ c 3))) (by prove_d0)
    ![FinSeq X,Sat X (opair (succ (succ ∅)) (opair b d)),Sat X b,Sat X d]
    (by simp [Fin.forall_fin_succ,finSeq_mem h hX,sat_mem h hX])).2 fun _ hs => mem_Sat_imp hs

end ReplaySteel.Transfer
