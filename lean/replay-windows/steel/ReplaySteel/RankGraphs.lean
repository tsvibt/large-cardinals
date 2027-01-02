module
public import Replay.WSequence
public import SetModel.SetTheory.SetModels

@[expose] public section

/-! Interpret Replay's graphs and rank recursion in an arbitrary small model. -/
open FirstOrder FirstOrder.Language SetModel Replay.Refutation.Hilbert
namespace ReplaySteel.Transfer
variable {V : Type} [L.Structure V]

abbrev rel (x y : V) : Prop := x ∈ y

variable [IsZFC V] {a b x y f o : V}

theorem pair_eq {z : V} (p : W.Pair rel x y z) : z = opair x y := by
  have un {u v z : V} (h : W.Unordered rel u v z) : z = upair u v :=
    SetModel.ext fun t => (h t).trans mem_upair.symm
  obtain ⟨u,v,hu,hv,h⟩ := p
  rw [un h, un hu, un hv]
  rfl

theorem graph_iff : W.App rel f x y ↔ opair x y ∈ f := by
  constructor
  · rintro ⟨z,hz,h⟩
    rwa [← pair_eq h]
  exact fun h => ⟨_, h, _, _, fun _ => mem_upair, fun _ => mem_upair, fun _ => mem_upair⟩

theorem fn_iff : W.FunOn rel f a ↔ IsFn f a := by
  constructor
  · intro h
    refine isFn_of (fun p hp => ?_) fun i hi => ?_
    · obtain ⟨i,hi,z,hz⟩ := h.1 _ hp
      exact ⟨i,z,hi,pair_eq hz⟩
    obtain ⟨z,hz,hu⟩ := h.2 i hi
    exact ⟨z,graph_iff.1 hz,fun w hw => hu _ (graph_iff.2 hw)⟩
  intro h
  constructor
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := h.mem_iff.1 hp
    exact ⟨i,hi,_,_,_,fun _ => mem_upair,fun _ => mem_upair,fun _ => mem_upair⟩
  exact fun i hi => ⟨_,graph_iff.2 (h.opair_app_mem hi),
    fun _ e => (h.opair_mem_iff hi).1 (graph_iff.1 e)⟩

theorem func_iff : W.FunTo rel f a b ↔ IsFunc f a b := by
  constructor
  · intro h
    have g := fn_iff.1 h.1
    exact g.isFunc fun i hi => h.2 _ _ (graph_iff.2 (g.opair_app_mem hi))
  exact fun h => ⟨fn_iff.2 h.isFn, fun _ _ e => (opair_mem_prod.1 (h.1 _ (graph_iff.1 e))).2⟩

theorem ord_iff : W.Ordinal rel a ↔ IsOrd a :=
  ⟨fun h => ⟨h.1,fun _ hx => (h.2 _ hx).1⟩,
   fun h => ⟨h.1,fun _ hx => ⟨h.2 _ hx,fun _ hy => (h.mem hx).trichotomy (h.mem hy)⟩⟩⟩

theorem lim_iff : W.LimitOrd rel a ↔ IsLim a := by
  constructor
  · intro h
    have ha := ord_iff.1 h.1
    refine ⟨ha, Classical.byContradiction fun e => h.2.1 (fun i hi => e ⟨i,hi⟩), fun i hi => ?_⟩
    obtain ⟨k,hk,hik⟩ := h.2.2 i hi
    exact (ha.mem hi).succ.mem_of_subset_of_mem ha (fun z hz =>
      (mem_succ.1 hz).elim (fun hzi => (ha.mem hk).trans hzi hik) (fun e => e.symm ▸ hik)) hk
  rintro ⟨ha,⟨i,hi⟩,hs⟩
  exact ⟨ord_iff.2 ha,fun e => e _ hi,fun j hj => ⟨_,hs j hj,mem_succ.2 (.inr rfl)⟩⟩

theorem omega_eq (h : W.Omega rel o) : o = omega := by
  have ho := lim_iff.1 h.1
  have sub : (omega : V) ⊆ o := fun _ hi =>
    omega_induction (P := fun i => i ∈ o) (by prove_def) (empty_mem_lim ho)
      (fun i _ => ho.2.2 i) hi
  exact ((isOrd_omega.subset_iff ho.1).1 sub).resolve_left
    (fun he => h.2 _ he (lim_iff.2 isLim_omega)) |>.symm

theorem level_eq (h : W.Level rel a b) : b = Vs a := by
  obtain ⟨ha,d,hd,f,⟨hf,hr⟩,hb⟩ := h
  have g := fn_iff.1 hf
  have hd' : d = succ a := SetModel.ext fun z => (hd z).trans mem_succ.symm
  subst d
  have ho := (ord_iff.1 ha).succ
  have hi : a ∈ succ a := mem_succ.2 (.inr rfl)
  rw [(g.opair_mem_iff hi).1 (graph_iff.1 hb)]
  refine IsOrd.induction (P := fun i => i ∈ succ a → app f i = Vs i)
    (fun i _ ih hia => SetModel.ext fun z => ?_) (ord_iff.1 ha) (by prove_def) hi
  rw [mem_Vs']
  refine (hr i hia _ (graph_iff.2 (g.opair_app_mem hia)) z).trans ?_
  constructor
  · rintro ⟨j,hj,u,hu,hzu⟩
    rw [(g.opair_mem_iff (ho.trans hj hia)).1 (graph_iff.1 hu), ih j hj (ho.trans hj hia)] at hzu
    exact ⟨j,hj,hzu⟩
  rintro ⟨j,hj,hz⟩
  refine ⟨j,hj,_,graph_iff.2 (g.opair_app_mem (ho.trans hj hia)),?_⟩
  rw [ih j hj (ho.trans hj hia)]
  exact hz

end ReplaySteel.Transfer
