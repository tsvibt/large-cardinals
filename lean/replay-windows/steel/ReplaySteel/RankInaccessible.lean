module
public import ReplaySteel.RankStrong

@[expose] public section

/-! Mark the domain of a potential cofinal function by adding that
ordinal to its graph. No ordered pair is transitive. -/
open FirstOrder FirstOrder.Language SetModel Replay.Refutation.Hilbert
namespace ReplaySteel.Transfer
variable {V : Type} [L.Structure V] [IsZFC V] {δ α f t κ a N j A : V}

private theorem not_trans_pair (x y : V) : ¬ SetModel.IsTrans (opair x y) := by
  intro h
  have hx := h (upair x x) (mem_upair.2 (.inl rfl)) x (mem_upair.2 (.inl rfl))
  rcases mem_upair.1 hx with e|e
  · have hh : x ∈ upair x x := mem_upair.2 (.inl rfl)
    rw [← e] at hh
    exact mem_irrefl x hh
  have hh : x ∈ upair x y := mem_upair.2 (.inl rfl)
  rw [← e] at hh
  exact mem_irrefl x hh

private theorem fixed_lt (h : StrongEmb A κ a t N j) (hat : a ∈ t) (ha : α ∈ a) (he : app j α = α) :
    α ∈ κ := by
  have ho := (high_of_strong h).image_ord h.κ_mem
  have hα := ho.trans ha h.l_mem
  by_contra hn
  have sub := ((ho.mem hα).mem_or_subset h.lim.1).resolve_left hn
  have ht := h.card.1.1
  have hαt := ht.1.trans ha hat
  have := h.isZT
  have e := (h.emb.subset_iff h.isTrans_Vs h.trans
    (ord_mem_Vs ht h.κ_mem) (ord_mem_Vs ht hαt)).2 sub
  rw [he] at e
  exact mem_irrefl α (e _ hα)

private theorem in_image (h : StrongEmb A κ a t N j) (hA : A ∈ Vs t)
    (hg : W.AgreesOn rel j A (Vs a)) {p : V} (hp : p ∈ A) (hpa : p ∈ Vs a) :
    p ∈ app j A := by
  obtain ⟨B,hB,e⟩ := hg
  rw [(h.emb.func.opair_mem_iff hA).1 (graph_iff.1 hB)] at e
  exact (e _ hpa).1 hp

/-- Every function on a smaller ordinal is bounded by an inaccessible
critical point above its domain. The empty function is allowed. -/
theorem bounded (h : W.Woodin rel δ) (hα : α ∈ δ) (hf : IsFunc f α δ) :
    ∃ κ, κ ∈ δ ∧ α ∈ κ ∧ IsInacc κ ∧ ∀ i, i ∈ α → app f i ∈ κ := by
  have hd := (woodin_base h).1
  have ho := hd.1.mem hα
  let A := f ∪ upair α α
  have hsub : A ⊆ Vs δ := by
    intro p hp
    rcases mem_union.1 hp with hp|hp
    · obtain ⟨i,hi,rfl⟩ := hf.isFn.mem_iff.1 hp
      exact opair_mem_Vs hd (ord_mem_Vs hd (hd.1.trans hi hα)) (ord_mem_Vs hd (hf.app_mem hi))
    rcases mem_upair.1 hp with rfl|rfl <;> exact ord_mem_Vs hd hα
  obtain ⟨κ,hκ,t,hdt,H⟩ := supply h hsub
  obtain ⟨a,N,j,ha,hαa,hj,hg⟩ := H α hα
  have ht := hj.card.1.1
  have hαt := ord_mem_Vs ht (ht.1.trans hα hdt)
  have hA := isTrans_mem_Vs ht hsub (Vs_mem_Vs ht hdt)
  -- The only transitive entry of the marked graph is its domain.
  have hακ : α ∈ κ := by
    have key := (hj.emb.d0_iff hj.isTrans_Vs hj.trans
      (P := fun _ c => ∀ p, p ∈ c 0 → (∀ y, y ∈ p → ∀ z, z ∈ y → z ∈ p) → p = c 1)
      (by prove_d0) ![A,α] (by simp [Fin.forall_fin_two,hA,hαt])).2
    have src : ∀ p, p ∈ A → SetModel.IsTrans p → p = α := by
      intro p hp hp'
      rcases mem_union.1 hp with hp|hp
      · obtain ⟨i,_,rfl⟩ := hf.isFn.mem_iff.1 hp
        exact (not_trans_pair _ _ hp').elim
      exact (mem_upair.1 hp).elim id id
    have m : α ∈ Vs a := by rw [mem_Vs (hd.1.mem ha),rk_ord ho]; exact hαa
    have e : α = app j α := key src α (in_image hj hA hg
      (mem_union.2 (.inr (mem_upair.2 (.inl rfl)))) m) ho.1
    exact fixed_lt hj (ht.1.trans ha hdt) hαa e.symm
  refine ⟨κ,hκ,hακ,hj.isInacc,fun i hi => ?_⟩
  -- Raise the strength above this pair, retaining the same κ.
  have hp := hf.opair_app_mem hi
  have hpA : opair i (app f i) ∈ A := mem_union.2 (.inl hp)
  obtain ⟨b,M,k,hb,hr,hk,he⟩ := H _ ((mem_Vs hd.1).1 (hsub _ hpA))
  have p := in_image hk hA he hpA ((mem_Vs (hd.1.mem hb)).2 hr)
  have hft : f ∈ Vs t := isTrans_mem_Vs ht (fun z hz => mem_union.2 (.inl hz) : f ⊆ A) hA
  have q := (hk.emb.d0_iff hk.isTrans_Vs hk.trans
    (P := fun _ c => ∀ z, z ∈ c 0 → z ∈ c 1 ∨ z = c 2)
    (by prove_d0) ![A,f,α] (by simp [Fin.forall_fin_succ,hA,hft,hαt])).2
    (fun z hz => (mem_union.1 hz).imp_right fun u => (mem_upair.1 u).elim id id) _ p
  have e := hk.crit.1 α hακ
  have pk : opair i (app f i) ∈ app k f := q.resolve_right fun eq =>
    not_trans_pair i (app f i) ((eq.trans e).symm ▸ ho.1)
  have g := map_func hk hft hαt (ord_mem_Vs ht hdt) hf
  rw [e] at g
  have := hk.isZT
  have eq := (hk.emb.map_app hk.isTrans_Vs hk.trans hft (hk.isTrans_Vs α hαt i hi)).2
  rw [hk.crit.1 i (hk.lim.1.trans hi hακ), ← (g.opair_mem_iff hi).1 pk] at eq
  have hv := (isTrans_Vs (hd.1.mem hb)).of_opair_mem ((mem_Vs (hd.1.mem hb)).2 hr)
  have hv' := (mem_Vs (hd.1.mem hb)).1 hv.2
  rw [rk_ord (hd.1.mem (hf.app_mem hi))] at hv'
  exact fixed_lt hk (ht.1.trans hb hdt) hv' eq

theorem inaccessible (h : W.Woodin rel δ) : IsInacc δ := by
  obtain ⟨hd,hω⟩ := woodin_base h
  refine ⟨⟨hd,fun α hα f hf => ?_⟩,hω,fun α hα => ?_⟩
  · obtain ⟨κ,hκ,_,_,hb⟩ := bounded h hα hf
    exact ⟨κ,hκ,hb⟩
  have g : IsFunc (lam α fun _ => ∅) α δ :=
    (isFn_lam α).isFunc fun _ hi => by rw [app_lam hi]; exact empty_mem_lim hd
  obtain ⟨κ,hκ,hακ,hI,_⟩ := bounded h hα g
  obtain ⟨β,hβ,e⟩ := hI.2.2 α hακ
  exact ⟨β,hd.1.trans hβ hκ,e⟩

end ReplaySteel.Transfer
