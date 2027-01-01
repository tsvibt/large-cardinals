module
public import ReplaySteel.Tails

@[expose] public section

/-! Induct on the model's remaining feedback budget. At the end of
each play, use the actual output family as the new board argument. -/

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal.Finite
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {f U d F W k : V}

theorem legal {s : V} (e : s = ∅ ∨ s = succ ∅) (n σ : V) :
    Legal n s (σ ∩ entries s n) := ⟨e,fun _ h => (mem_inter.1 h).2⟩

theorem uniform (hf : WoodinSequence f) (h : Free U) (hd : d ∈ (omega : V))
    (v : Valid d F W) (hk : k ∈ (omega : V)) :
    ∀ a l B t S R, a ∈ (omega : V) → l ∈ (omega : V) → t ∈ (omega : V) →
      GoodList (Ready U) B (succ l) → GoodList (Saved U) S t →
      GoodList (fun r => Settled U r a) R l →
      (sep omega fun n => Win (app W n) (scene n k a l B t S R)) ∈ U := by
  refine omega_induction (P := fun j =>
    ∀ a l B t S R, a ∈ (omega : V) → l ∈ (omega : V) → t ∈ (omega : V) →
      GoodList (Ready U) B (succ l) → GoodList (Saved U) S t →
      GoodList (fun r => Settled U r a) R l →
      (sep omega fun n => Win (app W n) (scene n j a l B t S R)) ∈ U)
    (by unfold GoodList; prove_def) ?_ ?_ hk
  · intro a l B t S R _ _ _ _ _ _
    exact h.ult.ae_mono (h.large _ empty_mem_omega) fun n hn _ => (v n hn).1 _ _ _ _ _ _
  intro j _ ih a l B t S R ha hl ht hb hs hr
  refine play h v ?_ hl ht hb hs
  intro t' S' s w ht' hs' fresh
  obtain ⟨c,hc,_,new,old,check⟩ := windows h ha hl hr fresh
  let P := lam omega fun n => app (app F n) (app w n)
  obtain ⟨b,σ,side,reg⟩ := registration hf h hd P
  have settled : GoodList (fun r => Settled U r c) R l := old
  have cont := ih _ _ _ _ _ _ hc (succ_mem_omega hl) ht' (hb.put reg) hs' (settled.put new)
  refine h.ult.ae_and check cont ?_ (by unfold Check; prove_def)
  intro n hn ok go
  rw [scene,project_put,rows_put,books,app_lam hn] at go
  unfold P at go
  rw [app_lam hn] at go
  exact ⟨b,_,c,legal side n σ,inspect_of_check hc ok,go⟩

private theorem nil_project (B n : V) : project B ∅ n = ∅ := by
  apply eq_empty_iff.2
  intro x hx
  rw [project,mem_lam] at hx
  obtain ⟨i,hi,_⟩ := hx
  exact notMem_empty _ hi

private theorem nil_rows (B n : V) : rows B ∅ n = ∅ := by
  apply eq_empty_iff.2
  intro x hx
  rw [rows,mem_lam] at hx
  obtain ⟨i,hi,_⟩ := hx
  exact notMem_empty _ hi

theorem opening (hf : WoodinSequence f) (h : Free U) (hd : d ∈ (omega : V))
    (v : Valid d F W) (hk : k ∈ (omega : V)) :
    (sep omega fun n => Opening n d k (app F n) (app W n)) ∈ U := by
  let P := lam omega fun n => app (app F n) ∅
  obtain ⟨s,σ,side,reg⟩ := registration hf h hd P
  have nil (p : V → Prop) : GoodList p ∅ (∅ : V) := fun i hi => (notMem_empty i hi).elim
  have cont := uniform hf h hd v hk _ _ _ _ _ _ hk empty_mem_omega empty_mem_omega
    ((nil _).put reg) (nil _) (nil _)
  refine h.ult.ae_mono cont ?_
  intro n hn go
  rw [scene,project_put,nil_project,nil_rows,books,app_lam hn] at go
  unfold P at go
  rw [app_lam hn] at go
  exact ⟨s,_,legal side n σ,go⟩

/-- One large set of horizons works against all boards and all internal
refutations. Neither the board nor the challenged histories need cohere
between horizons. -/
theorem many (hf : WoodinSequence f) (h : Free U)
    (hd : d ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    (sep omega fun n => Feedback n d k) ∈ U := by
  have pick (n : V) (_ : n ∈ (omega : V)) :
      ∃ p, Closed n d (pfst p) (psnd p) ∧
        (Opening n d k (pfst p) (psnd p) → Feedback n d k) := by
    by_cases win : Feedback n d k
    · refine ⟨opair ∅ ∅,?_,fun _ => win⟩
      rw [pfst_opair,psnd_opair]
      exact blank _ _ _
    unfold Feedback at win
    push Not at win
    obtain ⟨A,L,cl,bad⟩ := win
    refine ⟨opair A L,?_⟩
    rw [pfst_opair,psnd_opair]
    exact ⟨cl,fun o => (bad o).elim⟩
  obtain ⟨p,_,e⟩ := exists_fn (R := fun n p =>
    Closed n d (pfst p) (psnd p) ∧ (Opening n d k (pfst p) (psnd p) → Feedback n d k))
    omega pick
  let A := lam omega fun n => pfst (app p n)
  let L := lam omega fun n => psnd (app p n)
  have v : Valid d A L := by
    intro n hn
    unfold A L
    rw [app_lam hn,app_lam hn]
    exact (e n hn).1
  refine h.ult.ae_mono (opening hf h hd v hk) ?_
  intro n hn o
  unfold A L at o
  rw [app_lam hn,app_lam hn] at o
  exact (e n hn).2 o

theorem horizons (hf : WoodinSequence f) (hd : d ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    ∃ n, n ∈ (omega : V) ∧ k ∈ n ∧ Feedback n d k := by
  obtain ⟨U,h⟩ := exists_free (V := V)
  exact h.ult.ae_exists (P := fun n => k ∈ n ∧ Feedback n d k)
    (h.ult.ae_and (h.large _ hk) (many hf h hd hk) (fun _ _ a b => ⟨a,b⟩))

end
end ReplaySteel.Internal.Finite
