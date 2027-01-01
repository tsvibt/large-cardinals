module
public import ReplaySteel.Histories

@[expose] public section

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal.Finite
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {M : ℕ}
variable {U s P m i q d F W k a l B R : V}

theorem Good.end_row (g : Good U s P m ∅ q) :
    Correct U (opair s (outputs P q)) := by
  obtain ⟨hm,_,hq,e⟩ := g
  rw [familyGame,natRec_empty (H := familyMove) (by unfold familyMove; prove_def),
    mem_sep,and_iff_right (family_mem hm hq),psnd_opair] at e
  rwa [Correct,pfst_opair,psnd_opair]

theorem Good.advance (g : Good U s P m (succ i) q) (hi : i ∈ (omega : V)) :
    ((m ∈ (evs : V) ↔ s = ∅) ∧ ∃ z, z ∈ words V ∧ Good U s P (succ m) i (pushes q z)) ∨
    (¬ (m ∈ (evs : V) ↔ s = ∅) ∧ ∀ z, z ∈ words V → Good U s P (succ m) i (pushes q z)) := by
  obtain ⟨hm,_,hq,e⟩ := g
  rw [family_step hm hq hi] at e
  have next (z : V) (hz : z ∈ words V) :
      (opair (succ m) (pushes q z) ∈ familyGame U P i ↔ s = ∅) →
        Good U s P (succ m) i (pushes q z) :=
    fun w => ⟨succ_mem_omega hm,hi,pushes_mem hm hq hz,w⟩
  by_cases es : s = ∅
  · rcases e.2 es with ⟨em,z,hz,t⟩ | ⟨em,t⟩
    · exact .inl ⟨iff_of_true em es,z,hz,next z hz (iff_of_true t es)⟩
    · exact .inr ⟨fun eq => em (eq.2 es),fun z hz => next z hz (iff_of_true (t z hz) es)⟩
  · by_cases em : m ∈ (evs : V)
    · exact .inr ⟨fun eq => es (eq.1 em),fun z hz => next z hz
        (iff_of_false (fun t => es (e.1 (.inl ⟨em,z,hz,t⟩))) es)⟩
    have bad : ¬ ∀ z, z ∈ words V → opair (succ m) (pushes q z) ∈ familyGame U P i :=
      fun t => es (e.1 (.inr ⟨em,t⟩))
    push Not at bad
    obtain ⟨z,hz,t⟩ := bad
    exact .inl ⟨iff_of_false em es,z,hz,next z hz (iff_of_false t es)⟩

def scene (n k a l B t S R : V) : V :=
  ctx k a l (project B (succ l) n) t (project S t n) (rows R l n)

@[defn] theorem dscene {n k a l B t S R : (Fin M → V) → V}
    (hn : DT n) (hk : DT k) (ha : DT a) (hl : DT l) (hB : DT B) (ht : DT t) (hS : DT S) (hR : DT R) :
    DT fun c => scene (n c) (k c) (a c) (l c) (B c) (t c) (S c) (R c) := by unfold scene; prove_def

def Post (U d F W k a l B R : V) : Prop :=
  ∀ t S s w, t ∈ (omega : V) → GoodList (Saved U) S t → Correct U (opair s w) →
    (sep omega fun n => Finish n d (app F n) (app W n) k a l (project B (succ l) n)
      t (project S t n) (rows R l n) s (app w n)) ∈ U

def Valid (d F W : V) : Prop :=
  ∀ n, n ∈ (omega : V) → Closed n d (app F n) (app W n)

theorem tail (h : Free U) (v : Valid d F W) (finish : Post U d F W k a l B R)
    (hi : i ∈ (omega : V)) :
    ∀ t S s P m q, t ∈ (omega : V) → GoodList (Saved U) S t → Good U s P m i q →
      (sep omega fun n => Tail (app W n) (scene n (succ k) a l B t S R)
        (app (jobs s P m i q) n)) ∈ U := by
  refine omega_induction (P := fun j => ∀ t S s P m q, t ∈ (omega : V) →
    GoodList (Saved U) S t → Good U s P m j q →
    (sep omega fun n => Tail (app W n) (scene n (succ k) a l B t S R)
      (app (jobs s P m j q) n)) ∈ U) (by unfold GoodList; prove_def) ?_ ?_ hi
  · intro t S s P m q ht hs g
    refine h.ult.ae_mono (finish t S _ _ ht hs g.end_row) ?_
    intro n hn e
    rw [outputs,app_lam hn] at e
    rw [jobs,app_lam hn,scene]
    exact (v n hn).2.2.1 _ _ _ _ _ _ _ _ _ _ _ e
  intro j hj ih t S s P m q ht hs g
  let J := jobs s P m (succ j) q
  have saved : Saved U J := ⟨s,P,m,succ j,q,g,rfl⟩
  let step := fun n z => Next (app W n) k a l (project B (succ l) n) t (project S t n)
    (rows R l n) s (app P n) m j (app q n) z
  have cont (z : V) (gz : Good U s P (succ m) j (pushes q z)) :
      (sep omega fun n => step n (app z n)) ∈ U := by
    unfold step
    refine h.ult.ae_mono (ih _ _ _ _ _ _ (succ_mem_omega ht) (hs.put saved) gz) ?_
    intro n hn e
    unfold J at e
    rw [scene,project_put,jobs,app_lam hn,jobs,app_lam hn,pushes,app_lam hn] at e
    exact e
  rcases g.advance hj with ⟨turn,z,hz,gz⟩ | ⟨turn,all⟩
  · refine h.ult.ae_mono (cont z gz) ?_ (by unfold step; prove_def)
    intro n hn e
    rw [words,mem_sep] at hz
    rw [jobs,app_lam hn,scene]
    apply (v n hn).2.2.2
    exact .inl ⟨turn,_,mem_power.2 (hz.2 n hn),e⟩
  · have each := combine h (P := step) (by unfold step; prove_def)
      (fun z hz => cont z (all z hz))
    refine h.ult.ae_mono each ?_ (by unfold step; prove_def)
    intro n hn e
    rw [jobs,app_lam hn,scene]
    apply (v n hn).2.2.2
    exact .inr ⟨turn,e⟩

theorem play (h : Free U) (v : Valid d F W) (finish : Post U d F W k a l B R)
    {t S : V} (hl : l ∈ (omega : V)) (ht : t ∈ (omega : V))
    (hb : GoodList (Ready U) B (succ l)) (hs : GoodList (Saved U) S t) :
    (sep omega fun n => Win (app W n) (scene n (succ k) a l B t S R)) ∈ U := by
  let C := fun n => scene n (succ k) a l B t S R
  have go (J : V) (g : Saved U J) :
      (sep omega fun n => Tail (app W n) (C n) (app J n)) ∈ U := by
    obtain ⟨s,P,m,i,q,w,rfl⟩ := g
    exact tail h v finish w.2.1 _ _ _ _ _ _ ht hs w
  have reg : (sep omega fun n => ∀ j, j ∈ succ l → ∀ w, w ∈ power n →
      Tail (app W n) (C n) (app (app (project B (succ l) n) j) w)) ∈ U := by
    unfold C
    refine h.ult.sep_forall_mem (succ_mem_omega hl) (P := fun j n => ∀ w, w ∈ power n →
      Tail (app W n) (scene n (succ k) a l B t S R) (app (app (project B (succ l) n) j) w))
      (by prove_def) ?_
    intro j hj
    refine combine h (P := fun n w => Tail (app W n) (scene n (succ k) a l B t S R)
      (app (app (project B (succ l) n) j) w)) (by prove_def) ?_
    intro w hw
    refine h.ult.ae_mono (go _ (hb j hj w hw)) ?_ (by unfold C; prove_def)
    intro n hn e
    rw [opened,app_lam hn] at e
    rw [project,app_lam hj]
    exact e
  have oldJobs : (sep omega fun n => ∀ j, j ∈ t →
      Tail (app W n) (C n) (app (project S t n) j)) ∈ U := by
    unfold C
    refine h.ult.sep_forall_mem ht (P := fun j n => Tail (app W n)
      (scene n (succ k) a l B t S R) (app (project S t n) j)) (by prove_def) ?_
    intro j hj
    refine h.ult.ae_mono (go _ (hs j hj)) ?_ (by unfold C; prove_def)
    intro n _ e
    rw [project,app_lam hj]
    exact e
  unfold C at reg oldJobs
  refine h.ult.ae_and reg oldJobs ?_
  intro n hn x y
  exact (v n hn).2.1 _ _ _ _ _ _ _ x y

end
end ReplaySteel.Internal.Finite
