module
public import ReplaySteel.RankFormulas
public import SetModel.SetTheory.Delta0Embeddings

@[expose] public section

/-! From the cylindric test to preservation of standard formulas. -/
open FirstOrder FirstOrder.Language SetModel Replay.Refutation.Hilbert
namespace ReplaySteel.Transfer
variable {V : Type} [L.Structure V] [IsZFC V] {a b j : V}

private theorem patches (o a : V) : W.Cyl.Patches rel o a := by
  classical
  constructor
  · intro x hx
    have g : IsFunc (lam o fun _ => x) o a :=
      (isFn_lam o).isFunc fun i hi => by rw [app_lam hi]; exact hx
    refine ⟨_, func_iff.2 g, fun i hi => graph_iff.2 ?_⟩
    exact (g.opair_mem_iff hi).2 (app_lam (F := fun _ => x) hi).symm
  intro s hs i hi x hx
  have f := func_iff.1 hs
  let F := fun k => if k = i then x else app s k
  have e (k : V) (hk : k ∈ o) : app (lam o F) k = F k := app_lam hk (by unfold F; prove_def)
  have g : IsFunc (lam o F) o a := by
    refine (isFn_lam o (by unfold F; prove_def)).isFunc fun k hk => ?_
    rw [e k hk]
    unfold F
    split
    · exact hx
    exact f.app_mem hk
  refine ⟨_,func_iff.2 g,fun k hk hki y hy => graph_iff.2 ((g.opair_mem_iff hk).2 ?_),
    graph_iff.2 ((g.opair_mem_iff hi).2 ?_)⟩
  · rw [e k hk, show F k = app s k from ite_eq_right hki]
    exact (f.opair_mem_iff hk).1 (graph_iff.1 hy)
  rw [e i hi]
  exact (ite_eq_left rfl).symm

/-- The nonempty source supplies a default point for unused slots. -/
theorem standard (h : W.Elementary rel j a b) (ha : ∃ x, x ∈ a) : SetEmb j a b := by
  obtain ⟨x,hx⟩ := ha
  have g := func_iff.1 h.1
  refine ⟨g, fun {n} φ c hc => ?_⟩
  obtain ⟨p,hp⟩ := indexed (V := V) φ
  let σ : ℕ → W.Points rel a := fun i =>
    if hi : i < n then ⟨_,hc ⟨i,hi⟩⟩ else ⟨x,hx⟩
  have hs (i : Fin n) : (σ i).val = c i := by simp [σ,i.isLt]
  have hm (i : Fin n) : (h.1.atPoint (σ i)).val = app j (c i) := by
    rw [← hs]
    exact (g.opair_mem_iff (σ i).property).1 (graph_iff.1 (h.1.atPoint_app _))
  exact (hp b (h.1.atPoint ∘ σ) _ hm).symm.trans
    ((h.preserves mem_irrefl (fun w _ => patches w a) (fun w _ => patches w b) p σ).symm.trans
      (hp a σ c hs))

end ReplaySteel.Transfer
