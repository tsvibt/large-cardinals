module
public import ReplaySteel.Finite

@[expose] public section

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal.Finite
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {M : ℕ} {U : V}

/-- Universal Challenger move. Pick one counterexample at every
horizon where the test fails. -/
theorem combine (h : Free U) {P : V → V → Prop}
    (dp : DP fun c : Fin 2 → V => P (c 0) (c 1))
    (all : ∀ w, w ∈ words V → (sep omega fun n => P n (app w n)) ∈ U) :
    (sep omega fun n => ∀ a, a ∈ power n → P n a) ∈ U := by
  have defP : ∀ {m : ℕ} {f g : (Fin m → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) :=
    fun hf hg => DP.comp₂ dp hf hg
  have pick (n : V) (_ : n ∈ (omega : V)) :
      ∃ a, a ∈ power n ∧ (P n a → ∀ b, b ∈ power n → P n b) := by
    by_cases t : ∀ b, b ∈ power n → P n b
    · exact ⟨∅,mem_power.2 fun i hi => (notMem_empty i hi).elim,fun _ => t⟩
    push Not at t
    obtain ⟨a,ha,f⟩ := t
    exact ⟨a,ha,fun p => (f p).elim⟩
  obtain ⟨w,hw,e⟩ := exists_fn (R := fun n a =>
    a ∈ power n ∧ (P n a → ∀ b, b ∈ power n → P n b)) omega pick
  have hw' : w ∈ words V := by
    rw [words,mem_sep]
    exact ⟨mem_funcs.2 (hw.isFunc fun n hn => mem_power.2 fun i hi =>
      mem_omega_subset hn i (mem_power.1 (e n hn).1 i hi)),fun n hn => mem_power.1 (e n hn).1⟩
  exact h.ult.ae_mono (all w hw') fun n hn => (e n hn).2

def project (B l n : V) : V := lam l fun i => app (app B i) n

@[defn] theorem dproject {B l n : (Fin M → V) → V}
    (hB : DT B) (hl : DT l) (hn : DT n) :
    DT fun c => project (B c) (l c) (n c) := by unfold project; prove_def

def rows (R l n : V) : V :=
  lam l fun i => opair (pfst (app R i)) (app (psnd (app R i)) n)

@[defn] theorem drows {R l n : (Fin M → V) → V}
    (hR : DT R) (hl : DT l) (hn : DT n) :
    DT fun c => rows (R c) (l c) (n c) := by unfold rows; prove_def

open Classical
theorem isFn_put (B l x : V) : IsFn (put B l x) (succ l) :=
  isFn_lam _ (F := fun i => if i = l then x else app B i)

theorem project_put (B l x n : V) :
    project (put B l x) (succ l) n = put (project B l n) l (app x n) := by
  refine IsFn.ext (x := succ l) ?_ ?_ ?_
  · exact isFn_lam _
  · exact isFn_put _ _ _
  intro i hi
  rcases mem_succ.1 hi with hi | rfl
  · rw [old hi,project,project,app_lam (mem_succ.2 (.inl hi)),old hi,app_lam hi]
  · rw [last,project,app_lam (mem_succ.2 (.inr rfl)),last]

theorem rows_put (R l s w n : V) :
    rows (put R l (opair s w)) (succ l) n = put (rows R l n) l (opair s (app w n)) := by
  refine IsFn.ext (x := succ l) ?_ ?_ ?_
  · exact isFn_lam _
  · exact isFn_put _ _ _
  intro i hi
  rcases mem_succ.1 hi with hi | rfl
  · rw [old hi,rows,rows,app_lam (mem_succ.2 (.inl hi)),old hi,app_lam hi]
  · rw [last,rows,app_lam (mem_succ.2 (.inr rfl)),last,pfst_opair,psnd_opair]

theorem inspect_of_check {R l a b n : V} (hb : b ∈ (omega : V)) (h : Check R l a b n) :
    Inspect n (rows R l n) l a b := by
  refine ⟨hb,h.1,h.2.1,fun i hi => ?_⟩
  rw [rows,app_lam hi,psnd_opair,pfst_opair]
  exact h.2.2 i hi

def GoodList (P : V → Prop) (B l : V) : Prop := ∀ i, i ∈ l → P (app B i)

theorem GoodList.put {P : V → Prop} {B l x : V} (h : GoodList P B l) (hx : P x) :
    GoodList P (Finite.put B l x) (succ l) := by
  intro i hi
  rcases mem_succ.1 hi with hi | rfl
  · rw [old hi]
    exact h i hi
  · rwa [last]

def jobs (s P m i q : V) : V :=
  lam omega fun n => job s (app P n) m i (app q n)

@[defn] theorem djobs {s P m i q : (Fin M → V) → V}
    (hs : DT s) (hP : DT P) (hm : DT m) (hi : DT i) (hq : DT q) :
    DT fun c => jobs (s c) (P c) (m c) (i c) (q c) := by unfold jobs; prove_def

def Good (U s P m i q : V) : Prop :=
  m ∈ (omega : V) ∧ i ∈ (omega : V) ∧ q ∈ funcs omega (states m) ∧
  (opair m q ∈ familyGame U P i ↔ s = ∅)

@[defn] theorem dGood {u s P m i q : (Fin M → V) → V}
    (hu : DT u) (hs : DT s) (hP : DT P) (hm : DT m) (hi : DT i) (hq : DT q) :
    DP fun c => Good (u c) (s c) (P c) (m c) (i c) (q c) := by
  unfold Good familyGame familyMove
  prove_def

def Saved (U J : V) : Prop :=
  ∃ s P m i q, Good U s P m i q ∧ J = jobs s P m i q

@[defn] theorem dSaved {U J : (Fin M → V) → V}
    (hU : DT U) (hJ : DT J) :
    DP fun c => Saved (U c) (J c) := by unfold Saved; prove_def

def opened (T w : V) : V := lam omega fun n => app (app T n) (app w n)

@[defn] theorem dopened {T w : (Fin M → V) → V}
    (hT : DT T) (hw : DT w) :
    DT fun c => opened (T c) (w c) := by unfold opened; prove_def

def Ready (U T : V) : Prop := ∀ w, w ∈ words V → Saved U (opened T w)

@[defn] theorem dReady {U T : (Fin M → V) → V}
    (hU : DT U) (hT : DT T) :
    DP fun c => Ready (U c) (T c) := by unfold Ready; prove_def

def books (d s σ P : V) : V :=
  lam omega fun n => ticket n d s (σ ∩ entries s n) (app P n)

@[defn] theorem dbooks {d s σ P : (Fin M → V) → V}
    (hd : DT d) (hs : DT s) (hσ : DT σ) (hP : DT P) :
    DT fun c => books (d c) (s c) (σ c) (P c) := by unfold books; prove_def

theorem registration {f d : V} (hf : WoodinSequence f) (h : Free U) (hd : d ∈ (omega : V))
    (P : V) : ∃ s σ, (s = ∅ ∨ s = succ ∅) ∧ Ready U (books d s σ P) := by
  rcases ready hf h hd P with ⟨σ,_,win⟩ | ⟨σ,_,win⟩
  · refine ⟨∅,σ,.inl rfl,fun w hw => ⟨∅,P,∅,d,starts (responses ∅ σ w) w,
      ⟨empty_mem_omega,hd,starts_mem (responses_mem _ _ _) hw,iff_of_true (win w hw) rfl⟩,?_⟩⟩
    rw [words,mem_sep] at hw
    refine IsFn.ext (x := omega) ?_ ?_ ?_
    · exact isFn_lam _
    · exact isFn_lam _
    intro n hn
    rw [opened,app_lam hn,books,app_lam hn,ticket,app_lam (mem_power.2 (hw.2 n hn)),
      publicPair,ite_eq_left rfl,jobs,app_lam hn,starts,app_lam hn,responses,app_lam hn]
  · refine ⟨succ ∅,σ,.inr rfl,fun w hw => ⟨succ ∅,P,∅,d,starts w (responses (succ ∅) σ w),
      ⟨empty_mem_omega,hd,starts_mem hw (responses_mem _ _ _),
        iff_of_false (win w hw) (succ_ne_empty _)⟩,?_⟩⟩
    rw [words,mem_sep] at hw
    refine IsFn.ext (x := omega) ?_ ?_ ?_
    · exact isFn_lam _
    · exact isFn_lam _
    intro n hn
    rw [opened,app_lam hn,books,app_lam hn,ticket,app_lam (mem_power.2 (hw.2 n hn)),
      publicPair,ite_eq_right (succ_ne_empty _),jobs,app_lam hn,starts,app_lam hn,responses,app_lam hn]

end
end ReplaySteel.Internal.Finite
