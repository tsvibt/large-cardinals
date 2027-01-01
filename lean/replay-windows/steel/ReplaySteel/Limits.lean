module
public import ReplaySteel.Policy
public import SetModel.Reflection.PrikryTrees
public import SetModel.Determinacy.RepresentedOrdinals

@[expose] public section

/-! The finite-horizon family need not be coherent. Limits use an internal
ultrafilter on the model's ω containing all final segments. -/

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {m : ℕ} {U : V}

structure Free (U : V) : Prop where
  ult : IsUltOn omega U
  large : ∀ j, j ∈ (omega : V) → (sep omega fun n => j ∈ n) ∈ U

/-- Word families are indexed by the horizon. -/
def words (V : Type u) [L.Structure V] [IsZFC V] : V :=
  sep (funcs omega (power (omega : V))) fun w => ∀ n, n ∈ (omega : V) → app w n ⊆ n

def limit (U w : V) : V :=
  sep omega fun j => (sep omega fun n => j ∈ app w n) ∈ U

@[defn] theorem dtLimit {u w : (Fin m → V) → V} (hu : DT u) (hw : DT w) :
    DT fun c => limit (u c) (w c) := by unfold limit; prove_def

theorem limit_mem (U w : V) : limit U w ∈ power (omega : V) :=
  mem_power.2 fun _ h => by rw [limit,mem_sep] at h; exact h.1

theorem mem_limit {w j : V} (hj : j ∈ (omega : V)) :
    j ∈ limit U w ↔ (sep omega fun n => j ∈ app w n) ∈ U := by
  rw [limit,mem_sep,and_iff_right hj]

theorem limit_onto (h : Free U) {a : V} (ha : a ∈ power (omega : V)) :
    ∃ w, w ∈ words V ∧ limit U w = a := by
  let w := lam (omega : V) fun n => cut a n
  have small (n : V) (hn : n ∈ (omega : V)) : app w n ⊆ n := by
    rw [show app w n = cut a n from app_lam hn]
    intro j hj
    rw [cut,mem_sep] at hj
    exact hj.1
  have hw : w ∈ words V := by
    rw [words,mem_sep]
    exact ⟨mem_funcs.2 ((isFn_lam _).isFunc fun n hn =>
      mem_power.2 fun j hj => mem_omega_subset hn j (small n hn j hj)),small⟩
  refine ⟨w,hw,SetModel.ext fun j => ?_⟩
  constructor
  · intro hj
    rw [limit,mem_sep] at hj
    obtain ⟨n,hn,e⟩ := h.ult.ae_exists hj.2
    unfold w at e
    rw [app_lam hn,cut,mem_sep] at e
    exact e.2
  intro hj
  have hj' := mem_power.1 ha j hj
  rw [mem_limit hj']
  refine h.ult.ae_mono (h.large _ hj') ?_
  intro n hn e
  unfold w
  rw [app_lam hn,cut,mem_sep]
  exact ⟨e,hj⟩

theorem cut_limit (h : Free U) (w : V) {j : V} (hj : j ∈ (omega : V)) :
    (sep omega fun n => cut (app w n) j = cut (limit U w) j) ∈ U := by
  have all : (sep omega fun n => ∀ i, i ∈ j → (i ∈ app w n ↔ i ∈ limit U w)) ∈ U := by
    refine h.ult.sep_forall_mem hj (P := fun i n => i ∈ app w n ↔ i ∈ limit U w)
      (by prove_def) ?_
    intro i hi
    have eq := mem_limit (U := U) (w := w) (mem_omega_subset hj i hi)
    by_cases e : i ∈ limit U w
    · exact h.ult.ae_mono (eq.1 e) fun _ _ t => iff_of_true t e
    · exact h.ult.ae_mono (h.ult.ae_not (mt eq.2 e)) fun _ _ t => iff_of_false t e
  exact h.ult.ae_mono all fun _ _ t => cut_iff.2 t

private theorem agree_ae (h : Free U) {A B : V → Prop}
    (a : DP fun c : Fin 1 → V => A (c 0)) (b : DP fun c : Fin 1 → V => B (c 0))
    (e : (sep omega fun n => A n ↔ B n) ∈ U) :
    sep omega A ∈ U ↔ sep omega B ∈ U :=
  ⟨fun t => h.ult.ae_and e t (fun _ _ he => he.mp),
   fun t => h.ult.ae_and e t (fun _ _ he => he.mpr)⟩

@[defn] theorem dtReply {s σ n a : (Fin m → V) → V}
    (hs : DT s) (hσ : DT σ) (hn : DT n) (ha : DT a) :
    DT fun c => reply (s c) (σ c) (n c) (a c) := by unfold reply; prove_def

@[defn] theorem dtEntries {s n : (Fin m → V) → V} (hs : DT s) (hn : DT n) :
    DT fun c => entries (s c) (n c) := by unfold entries; prove_def

def responses (s σ w : V) : V :=
  lam omega fun n => reply s (σ ∩ entries s n) n (app w n)

theorem responses_mem (s σ w : V) : responses s σ w ∈ words V := by
  have small (n : V) (hn : n ∈ (omega : V)) : app (responses s σ w) n ⊆ n := by
    rw [responses,app_lam hn]
    exact mem_power.1 (reply_mem _ _ _ _)
  rw [words,mem_sep]
  refine ⟨mem_funcs.2 ?_,small⟩
  unfold responses
  exact (isFn_lam _).isFunc fun n hn =>
    mem_power.2 fun j hj => mem_omega_subset hn j (small n hn j hj)

theorem reply_limit (h : Free U) (s σ w : V) :
    limit U (responses s σ w) = reply s σ omega (limit U w) := by
  apply SetModel.ext
  intro j
  rw [limit,mem_sep,reply,mem_sep]
  apply and_congr_right
  intro hj
  have ho : obs s j ∈ (omega : V) := by
    unfold obs
    split
    · exact hj
    · exact succ_mem_omega hj
  have eq (n : V) (hn : n ∈ (omega : V)) (hj' : j ∈ n)
      (e : cut (app w n) (obs s j) = cut (limit U w) (obs s j)) :
      j ∈ app (responses s σ w) n ↔ opair j (cut (limit U w) (obs s j)) ∈ σ := by
    have sub : cut (limit U w) (obs s j) ⊆ obs s j := by
      intro i hi
      rw [cut,mem_sep] at hi
      exact hi.1
    rw [responses,app_lam hn,reply,mem_sep,and_iff_right hj',
      e,mem_inter,and_iff_left (entry_iff.2 ⟨hj',sub⟩)]
  constructor
  · intro t
    have hits : (sep omega fun n => j ∈ n ∧ j ∈ app (responses s σ w) n) ∈ U :=
      h.ult.ae_and (h.large _ hj) t fun _ _ a b => ⟨a,b⟩
    have pos : (sep omega fun _ : V => opair j (cut (limit U w) (obs s j)) ∈ σ) ∈ U :=
      h.ult.ae_and hits (cut_limit h w ho) fun n hn a b => (eq n hn a.1 b).1 a.2
    exact (h.ult.ae_exists pos).choose_spec.2
  · exact fun t => h.ult.ae_and (h.large _ hj) (cut_limit h w ho)
      fun n hn a b => (eq n hn a b).2 t

/-- All fixed finite tuple keys eventually agree, including keys of
nonstandard length and at nonstandard depth. -/
def Tracks (U q p : V) : Prop :=
  ∀ j, j ∈ (omega : V) → (sep omega fun n => app (app q n) j = app p j) ∈ U

@[defn] theorem dpTracks {u q p : (Fin m → V) → V} (hu : DT u) (hq : DT q) (hp : DT p) :
    DP fun c => Tracks (u c) (q c) (p c) := by unfold Tracks; prove_def

def starts (x y : V) : V := lam omega fun n => start (app x n) (app y n)
def pushes (q z : V) : V := lam omega fun n => push (app q n) (app z n)

@[defn] theorem dtPushes {q z : (Fin m → V) → V} (hq : DT q) (hz : DT z) :
    DT fun c => pushes (q c) (z c) := by unfold pushes; prove_def

theorem tracks_start (h : Free U) (x y : V) :
    Tracks U (starts x y) (start (limit U x) (limit U y)) := by
  intro j hj
  refine h.ult.ae_and (cut_limit h x (succ_mem_omega hj)) (cut_limit h y (succ_mem_omega hj)) ?_
  intro n hn e f
  rw [starts,app_lam hn,start,start,app_lam hj,app_lam hj,e,f]

theorem tracks_push (h : Free U) {q p : V} (t : Tracks U q p) (z : V) :
    Tracks U (pushes q z) (push p (limit U z)) := by
  intro j hj
  refine h.ult.ae_and (t j hj) (cut_limit h z (succ_mem_omega hj)) ?_
  intro n hn e f
  rw [pushes,app_lam hn,push,push,app_lam hj,app_lam hj,e,f]

def tableLimit (U F : V) : V :=
  sep (bigU omega fun n => app F n) fun a => (sep omega fun n => a ∈ app F n) ∈ U

theorem tableLimit_iff (h : Free U) (F a : V) :
    a ∈ tableLimit U F ↔ (sep omega fun n => a ∈ app F n) ∈ U := by
  rw [tableLimit,mem_sep,mem_bigU]
  exact ⟨And.right,fun t => ⟨h.ult.ae_exists t,t⟩⟩

/-- Clip the output at its own horizon. -/
def outputs (F q : V) : V :=
  lam omega fun n => cut (output (app F n) (app q n)) n

@[defn] theorem dtOutputs {F q : (Fin m → V) → V} (hF : DT F) (hq : DT q) :
    DT fun c => outputs (F c) (q c) := by unfold outputs; prove_def

theorem output_limit (h : Free U) (F : V) {q p : V} (t : Tracks U q p) :
    limit U (outputs F q) = output (tableLimit U F) p := by
  apply SetModel.ext
  intro j
  rw [limit,mem_sep,output,mem_sep]
  apply and_congr_right
  intro hj
  rw [tableLimit_iff h]
  refine agree_ae h (by prove_def) (by prove_def) ?_
  refine h.ult.ae_and (h.large j hj) (t j hj) ?_
  intro n hn hj' e
  rw [outputs,app_lam hn,cut,mem_sep,and_iff_right hj',output,mem_sep,and_iff_right hj,e]

end
end ReplaySteel.Internal
