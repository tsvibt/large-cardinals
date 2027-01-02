module
public import ReplaySteel.RankModel
public import ReplaySteel.RankSatisfaction
public import ReplaySteel.RankInaccessible
public import ReplaySteel.OmegaFeedback

@[expose] public section

/-! From the rank-segment presentation to internal PA satisfaction. -/
open FirstOrder FirstOrder.Language SetModel Replay.Refutation.Hilbert
namespace ReplaySteel.Transfer
variable {V : Type} [L.Structure V] [IsZFC V] {δ A κ a t N j l μ f o : V}

/-- The successor cardinal of κ is still below δ. -/
theorem domain (hd : IsInacc δ) (hκ : κ ∈ δ) (hω : omega ⊆ κ) :
    ∃ μ, μ ∈ δ ∧ SmallCard μ ∧ κ ∈ μ ∧ ¬ μ ≼ᶜ κ := by
  obtain ⟨μ,hm,e⟩ := exists_succCard (leC_of_subset hω)
  have ho := hd.1.1.1
  have hk := (e κ).2 ⟨ho.mem hκ,.refl _⟩
  obtain ⟨β,hβ,hp⟩ := hd.2.2 κ hκ
  have sub : μ ⊆ β := ((ho.mem hβ).mem_or_subset hm.isOrd).resolve_left fun hh =>
    not_power_leC κ (hp.trans ((e β).1 hh).2)
  exact ⟨μ,hm.isOrd.mem_of_subset_of_mem ho sub hβ,hm,hk,hm.1.isCard.2 κ hk⟩

/-- Restrict the graph to Vμ, with target the set j(Vμ), for any lower
strength l. No equality between j(Vμ) and an ambient rank is needed. -/
theorem restrict_strong (h : StrongEmb A κ a t N j) (hm : IsLim μ)
    (hmt : μ ∈ t) (hkm : κ ∈ μ) (hl : l ∈ a) :
    let r := lam (Vs μ) (app j)
    let B := app j (Vs μ)
    SetModel.IsTrans B ∧ IsElemEmb r (Vs μ) B ∧ IsCrit r κ ∧ l ∈ app r κ ∧
      Vs l ⊆ B ∧ app r (A ∩ Vs κ) ∩ Vs l = A ∩ Vs l := by
  have ht := h.card.1.1
  have hmV := Vs_mem_Vs ht hmt
  have hk := ord_mem_Vs hm hkm
  have hkV := Vs_mem_Vs hm hkm
  have hB := h.emb.isTrans_app h.isTrans_Vs h.trans hmV (isTrans_Vs hm.1)
  have ho := (high_of_strong h).image_ord h.κ_mem
  have ha := ho.mem h.l_mem
  have sub := Vs_mono (ha.mem hl) ha (ha.1 _ hl)
  have hA : A ∩ Vs κ ∈ Vs μ := isTrans_mem_Vs hm (fun x hx => (mem_inter.1 hx).2) hkV
  refine ⟨hB,restrict_elementary h hmV,⟨fun i hi => ?_,?_⟩,?_,fun x hx => ?_,?_⟩
  · rw [app_lam ((isTrans_Vs hm.1) _ hk i hi), h.crit.1 i hi]
  · rw [app_lam hk]
    exact h.crit.2
  · rw [app_lam hk]
    exact ho.trans hl h.l_mem
  · exact hB _ ((h.emb.mem_iff h.Vsκ_mem hmV).2 hkV) x (h.Vs_sub x (sub x hx))
  rw [app_lam hA]
  refine SetModel.ext fun x => ?_
  rw [mem_inter,mem_inter]
  refine and_congr_left fun hx => ?_
  have e := congrArg (x ∈ ·) h.agree
  simpa only [mem_inter,sub x hx,and_true,eq_iff_iff] using e

/-- The upper-bound direction, at a single cardinal. -/
theorem woodin (h : W.Woodin rel δ) : IsWoodin δ := by
  have hd := inaccessible h
  refine ⟨hd,fun A hA => ?_⟩
  obtain ⟨κ,hκ,t,hdt,H⟩ := supply h hA
  refine ⟨κ,hκ,fun l hl => ?_⟩
  obtain ⟨a,N,j,_,hla,hj,_⟩ := H l hl
  obtain ⟨μ,hm,hm',hkm,hc⟩ := domain hd hκ hj.omega_sub
  exact ⟨μ,hm,hc,_,_,restrict_strong hj hm'.1.1 (hj.card.isOrd.trans hm hdt) hkm hla⟩

theorem sequence (ho : W.Omega rel o) (h : W.Sequence rel o f) : WoodinSequence f := by
  rw [omega_eq ho] at h
  have g := fn_iff.1 h.1
  have e (i : V) (hi : i ∈ (omega : V)) : W.App rel f i (app f i) :=
    graph_iff.2 (g.opair_app_mem hi)
  exact ⟨g,fun i j hi hj hij => h.2.1 i j hij _ (e i hi) _ (e j hj),
    fun i hi => woodin (h.2.2 i _ (e i hi))⟩

theorem of_sentence {s : ℕ → V} (h : W.infinitelyMany.eval rel s) :
    ∃ f : V, WoodinSequence f := by
  obtain ⟨o,ho,f,hf⟩ := (W.infinitelyMany_eval rel s).1 h
  exact ⟨f,sequence ho hf⟩

open Replay.Host Replay.Host.Arith ReplaySteel.Internal ReplaySteel.Internal.Numerals

theorem feedback {s : ℕ → V} (h : W.infinitelyMany.eval rel s) (ρ : ℕ → NatObj V) :
    Fm.raw (probe V) (binary V).key ρ PA.feedback := by
  obtain ⟨_,hf⟩ := of_sentence h
  exact internal_feedback hf ρ

theorem feedback_of_models (h : Models (rel (V := V)) W.omegaAxioms) (ρ : ℕ → NatObj V) :
    Fm.raw (probe V) (binary V).key ρ PA.feedback := by
  have : Nonempty V := ⟨∅⟩
  obtain ⟨_,o,ho,f,hf⟩ := (W.omega_models rel).1 h
  exact internal_feedback (sequence ho hf) ρ

section ReplayModel
variable {D : Type} [Nonempty D] {R : D → D → Prop}

theorem replay_zfc (h : Models R W.omegaAxioms) :
    letI := structureOf R
    IsZFC D := by
  let str := structureOf R
  exact zfc ((W.omega_models R).1 h).1

/-- Satisfaction on the internal arithmetic of any nonempty small Replay
model. Both the structure and its ZFC laws are supplied here. -/
theorem feedback_of_replay (h : Models R W.omegaAxioms) :
    letI := structureOf R
    letI := replay_zfc h
    ∀ ρ : ℕ → NatObj D, Fm.raw (probe D) (binary D).key ρ PA.feedback := by
  let str := structureOf R
  have := replay_zfc h
  exact feedback_of_models h

end ReplayModel
end ReplaySteel.Transfer
