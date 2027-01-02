module
public import ReplaySteel.OmegaSyntax
public import ReplaySteel.RankGraphs
public import ReplaySteel.OmegaBinary

@[expose] public section
/-! Graph witnesses for the arithmetic operations live in the model.
Uniqueness of their outputs uses internal induction with the graph as parameter. -/
open FirstOrder FirstOrder.Language SetModel Replay.Refutation.Hilbert
open ReplaySteel.Transfer ReplaySteel.Internal.Numerals
namespace ReplaySteel.Interpret
variable {V : Type} [L.Structure V] [IsZFC V] {x y z : V}

theorem empty_iff : W.EmptySet rel x ↔ x = ∅ := by
  refine ⟨fun h => SetModel.ext fun t => iff_of_false (h t) (notMem_empty t),?_⟩
  rintro rfl
  exact notMem_empty

theorem successor_iff : W.Successor rel x y ↔ y = succ x :=
  ⟨fun h => SetModel.ext fun t => (h t).trans mem_succ.symm,
    fun e _ => e.symm ▸ mem_succ⟩

theorem omega_iff : W.Omega rel x ↔ x = omega := by
  refine ⟨omega_eq,?_⟩
  rintro rfl
  refine ⟨lim_iff.2 isLim_omega, fun i hi hl => ?_⟩
  have h := lim_iff.1 hl
  exact mem_irrefl i (omega_induction (P := fun j => j ∈ i) (by prove_def)
    (empty_mem_lim h) (fun j _ => h.2.2 j) hi)

/-- Only the values of the step relation on the intended trajectory matter. -/
theorem run_iff {start : V} {step : V → V → Prop}
    (F : V → V) (hd : DT fun c : Fin 1 → V => F (c 0))
    (hm : ∀ i, i ∈ (omega : V) → F i ∈ (omega : V)) (h0 : F ∅ = start)
    (hs : ∀ i, i ∈ (omega : V) → ∀ v, step (F i) v ↔ v = F (succ i))
    (hy : y ∈ (omega : V)) :
    Run rel omega start y z step ↔ z = F y := by
  constructor
  · rintro ⟨f,hf,hz,⟨e,he,hb⟩,hr⟩
    have g := (func_iff.1 hf).isFn
    have he' := empty_iff.1 he
    subst e
    have atF (i : V) (hi : i ∈ (omega : V)) : W.App rel f i (app f i) :=
      graph_iff.2 (g.opair_app_mem hi)
    rw [(g.opair_mem_iff hy).1 (graph_iff.1 hz)]
    refine omega_induction (P := fun i => app f i = F i)
      (DP.eq (by prove_def) hd) ?_ ?_ hy
    · rw [h0]
      exact ((g.opair_mem_iff empty_mem_omega).1 (graph_iff.1 hb)).symm
    intro i hi ih
    apply (hs i hi _).1
    exact hr i hi _ (successor_iff.2 rfl) _ (ih ▸ atF i hi) _ (atF _ (succ_mem_omega hi))
  rintro rfl
  have g := isFn_lam (omega : V) hd
  have atF (i : V) (hi : i ∈ (omega : V)) (v : V) :
      W.App rel (lam omega F) i v ↔ v = F i := by
    rw [graph_iff, g.opair_mem_iff hi, app_lam hi hd]
  refine ⟨_,func_iff.2 (g.isFunc fun i hi => ?_),(atF y hy _).2 rfl,
    ⟨_,empty_iff.2 rfl,(atF _ empty_mem_omega _).2 h0.symm⟩,?_⟩
  · rw [app_lam hi hd]
    exact hm i hi
  intro i hi j hj u hu v hv
  have ej := successor_iff.1 hj
  subst j
  rw [(atF _ hi _).1 hu]
  exact (hs _ hi _).2 ((atF _ (succ_mem_omega hi) _).1 hv)

theorem sum_iff (hx : x ∈ (omega : V)) (hy : y ∈ (omega : V)) :
    Sum rel omega x y z ↔ z = addN x y := by
  refine run_iff (addN x) (by prove_def) (fun _ hi => addN_mem hx hi) (addN_zero x) ?_ hy
  intro i _ v
  rw [successor_iff,addN_succ]

theorem product_iff (hx : x ∈ (omega : V)) (hy : y ∈ (omega : V)) :
    Product rel omega x y z ↔ z = times x y := by
  simp only [Product,empty_iff,exists_eq_left]
  refine run_iff (times x) (by prove_def) (fun _ hi => times_mem hx hi) (times_zero x) ?_ hy
  intro i hi v
  rw [sum_iff (times_mem hx hi) hx,times_succ x hi]

end ReplaySteel.Interpret
