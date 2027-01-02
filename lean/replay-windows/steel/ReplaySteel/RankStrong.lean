module
public import ReplaySteel.RankImage
public import SetModel.SetTheory.DerivedMeasures

@[expose] public section

/-! Choose a high regular domain to use the upstream theory of strong
embeddings. This stage does not require internal elementarity. -/
open FirstOrder FirstOrder.Language SetModel Replay.Refutation.Hilbert
namespace ReplaySteel.Transfer
variable {V : Type} [L.Structure V] [IsZFC V] {δ A κ a t : V}

theorem high_of_strong {N j : V} (h : StrongEmb A κ a t N j) : High t κ N j :=
  ⟨h.card.1.1,h.card.2.1,h.κ_mem,h.trans,h.emb⟩

theorem map_func {N j f x y : V} (h : StrongEmb A κ a t N j)
    (hf : f ∈ Vs t) (hx : x ∈ Vs t) (hy : y ∈ Vs t) (g : IsFunc f x y) :
    IsFunc (app j f) (app j x) (app j y) :=
  (h.emb.d0_iff h.isTrans_Vs h.trans (P := fun _ c => IsFunc (c 0) (c 1) (c 2))
    (D0.isFunc ⟨0,fun _ _ => rfl⟩ ⟨1,fun _ _ => rfl⟩ ⟨2,fun _ _ => rfl⟩)
    ![f,x,y] (by simp [Fin.forall_fin_succ,hf,hx,hy])).2 g

theorem high_witness (ht : SmallCard t) (hκ : κ ∈ a) (hat : a ∈ t)
    (hA : A ∈ Vs t) (hw : W.Witness rel (Vs t) (Vs a) a κ A) :
    ∃ N j, StrongEmb A κ a t N j ∧ W.AgreesOn rel j A (Vs a) := by
  obtain ⟨N,j,hN,hj,⟨hf,y,hy,hay⟩,hs,hg⟩ := hw
  have hl := ht.1.1
  have hk := ht.isOrd.trans hκ hat
  have hkV := ord_mem_Vs hl hk
  have he := standard hj ⟨_,hkV⟩
  have hT := isTrans_Vs ht.isOrd
  have fixj (i : V) (hi : i ∈ κ) : app j i = i :=
    ((he.func.opair_mem_iff (hT _ hkV _ hi)).1 (graph_iff.1 (hf _ hi))).symm
  have haj : a ∈ app j κ := (he.func.opair_mem_iff hkV).1 (graph_iff.1 hy) ▸ hay
  have H : High t κ N j := ⟨hl,ht.2.1,hk,hN,he⟩
  have hjo := H.image_ord hk
  have hc : IsCrit j κ := ⟨fixj,hjo.trans hκ haj⟩
  obtain ⟨hlk,hω⟩ := he.isLim_crit hT hN (ht.isOrd.mem hk) hkV hc
  exact ⟨N,j,⟨ht,hk,hlk,hω,hN,he,hc,haj,H.image (ht.isOrd.mem hat) haj hs,
    H.agreement (ht.isOrd.mem hat) haj hs hA hg⟩,hg⟩

theorem woodin_base (h : W.Woodin rel δ) : IsLim δ ∧ omega ∈ δ := by
  obtain ⟨o,ho,hod⟩ := h.2.2.1
  exact ⟨lim_iff.1 h.2.1, omega_eq ho ▸ hod⟩

/-- One critical point works for every requested lower bound. The high
domain is chosen once, independently of the strength. -/
theorem supply (h : W.Woodin rel δ) (hA : A ⊆ Vs δ) :
    ∃ κ, κ ∈ δ ∧ ∃ t, δ ∈ t ∧ ∀ l, l ∈ δ →
      ∃ a N j, a ∈ δ ∧ l ∈ a ∧ StrongEmb A κ a t N j ∧ W.AgreesOn rel j A (Vs a) := by
  obtain ⟨hd,hω⟩ := woodin_base h
  obtain ⟨d,he,H⟩ := h.2.2.2
  rw [level_eq he] at H
  obtain ⟨κ,hκ,_,hs⟩ := H A hA
  obtain ⟨t,ht,ht'⟩ := exists_succCard (leC_of_subset (hd.1.1 _ hω))
  have hdt := (ht' δ).2 ⟨hd.1,.refl _⟩
  refine ⟨κ,hκ,t,hdt,fun l hl => ?_⟩
  obtain ⟨a,ha,hka,hla⟩ := W.higher_strength h.2.1 hκ hl
  obtain ⟨u,v,hu,hv,hw⟩ := hs a ha hka t (ord_iff.2 ht.isOrd) hdt
  rw [level_eq hu,level_eq hv] at hw
  obtain ⟨N,j,hj,hg⟩ := high_witness ht hka (ht.isOrd.trans ha hdt)
    (isTrans_mem_Vs ht.1.1 hA (Vs_mem_Vs ht.1.1 hdt)) hw
  exact ⟨a,N,j,ha,hla,hj,hg⟩

end ReplaySteel.Transfer
