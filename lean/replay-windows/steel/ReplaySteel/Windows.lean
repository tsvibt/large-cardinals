module
public import ReplaySteel.Families
public import ReplaySteel.Free

@[expose] public section

/-! Simultaneous inspection of internally finite lists of earlier rows.
The new row settles by the right endpoint but is not inspected yet. -/

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {U : V} {m : ℕ}

def Hit (w a b : V) : Prop := ∃ j, j ∈ b ∧ j ∉ a ∧ j ∈ w

def Correct (U r : V) : Prop := Often (limit U (psnd r)) ↔ pfst r = ∅

def Settled (U r a : V) : Prop :=
  Correct U r ∧ (pfst r ≠ ∅ → limit U (psnd r) ⊆ a)

def Check (R l a b n : V) : Prop :=
  a ∈ b ∧ b ⊆ n ∧ ∀ i, i ∈ l →
    (Hit (app (psnd (app R i)) n) a b ↔ pfst (app R i) = ∅)

omit [IsZFC V] in
@[defn] theorem dpHit {w a b : (Fin m → V) → V} (hw : DT w) (ha : DT a) (hb : DT b) :
    DP fun c => Hit (w c) (a c) (b c) := by unfold Hit; prove_def

@[defn] theorem dpSettled {u r a : (Fin m → V) → V} (hu : DT u) (hr : DT r) (ha : DT a) :
    DP fun c => Settled (u c) (r c) (a c) := by unfold Settled Correct; prove_def

theorem settles {r : V} (h : Correct U r) :
    ∃ b, b ∈ (omega : V) ∧ Settled U r b := by
  by_cases e : pfst r = ∅
  · exact ⟨_,empty_mem_omega,h,fun ne => (ne e).elim⟩
  have neg := mt h.mp e
  unfold Often at neg
  push Not at neg
  obtain ⟨i,hi,t⟩ := neg
  refine ⟨_,succ_mem_omega hi,h,fun _ j hj => ?_⟩
  have oj := isOrd_of_mem_omega (mem_power.1 (limit_mem _ _) j hj)
  exact (oj.mem_succ_iff (isOrd_of_mem_omega hi)).2
    (((isOrd_of_mem_omega hi).not_mem_iff oj).1 (t j hj))

theorem Settled.mono {r a b : V} (h : Settled U r a) (s : a ⊆ b) : Settled U r b :=
  ⟨h.1,fun e j hj => s j (h.2 e j hj)⟩

theorem one_window {r a : V} (ha : a ∈ (omega : V)) (hr : Settled U r a) :
    ∃ b, b ∈ (omega : V) ∧ ∀ c, b ⊆ c → (Hit (limit U (psnd r)) a c ↔ pfst r = ∅) := by
  by_cases e : pfst r = ∅
  · obtain ⟨j,hj,lt⟩ := hr.1.mpr e a ha
    have hj' := mem_power.1 (limit_mem _ _) j hj
    exact ⟨_,succ_mem_omega hj',fun c s => iff_of_true
      ⟨j,s j (mem_succ.2 (.inr rfl)),mem_asymm lt,hj⟩ e⟩
  · refine ⟨a,ha,fun _ _ => iff_of_false ?_ e⟩
    rintro ⟨j,_,out,hj⟩
    exact out (hr.2 e j hj)

theorem common_bound {a l : V} (ha : a ∈ (omega : V)) (hl : l ∈ (omega : V)) (R : V) :
    (∀ i, i ∈ l → Settled U (app R i) a) →
    ∃ b, b ∈ (omega : V) ∧ a ∈ b ∧ ∀ c, b ⊆ c → ∀ i, i ∈ l →
      (Hit (limit U (psnd (app R i))) a c ↔ pfst (app R i) = ∅) := by
  refine omega_induction (P := fun k => (∀ i, i ∈ k → Settled U (app R i) a) →
    ∃ b, b ∈ (omega : V) ∧ a ∈ b ∧ ∀ c, b ⊆ c → ∀ i, i ∈ k →
      (Hit (limit U (psnd (app R i))) a c ↔ pfst (app R i) = ∅)) (by prove_def) ?_ ?_ hl
  · exact fun _ => ⟨_,succ_mem_omega ha,mem_succ.2 (.inr rfl),
      fun _ _ i hi => (notMem_empty i hi).elim⟩
  intro k _ ih h
  obtain ⟨b,hb,lt,old⟩ := ih fun i hi => h i (mem_succ.2 (.inl hi))
  obtain ⟨d,hd,new⟩ := one_window ha (h k (mem_succ.2 (.inr rfl)))
  refine ⟨_,isOrd_omega.union_mem hb hd,mem_union.2 (.inl lt),fun c s i hi => ?_⟩
  rcases mem_succ.1 hi with hi | rfl
  · exact old c (fun j hj => s j (mem_union.2 (.inl hj))) i hi
  · exact new c (fun j hj => s j (mem_union.2 (.inr hj)))

/-- The same endpoint works on a large set of horizons. The score on old
rows uses the old cut, while the next round starts with all rows settled. -/
theorem windows (h : Free U) {a l R r : V} (ha : a ∈ (omega : V)) (hl : l ∈ (omega : V))
    (hr : ∀ i, i ∈ l → Settled U (app R i) a) (fresh : Correct U r) :
    ∃ c, c ∈ (omega : V) ∧ a ∈ c ∧ Settled U r c ∧
      (∀ i, i ∈ l → Settled U (app R i) c) ∧ (sep omega (Check R l a c)) ∈ U := by
  obtain ⟨b,hb,ab,all⟩ := common_bound ha hl R hr
  obtain ⟨d,hd,new⟩ := settles fresh
  let c := b ∪ d
  have hc : c ∈ (omega : V) := isOrd_omega.union_mem hb hd
  have lt : a ∈ c := mem_union.2 (.inl ab)
  have bound := all c (fun _ t => mem_union.2 (.inl t))
  refine ⟨c,hc,lt,new.mono (fun _ t => mem_union.2 (.inr t)),
    fun i hi => (hr i hi).mono (fun _ t => (isOrd_of_mem_omega hc).trans t lt),?_⟩
  have agree : (sep omega fun n => ∀ i, i ∈ l →
      cut (app (psnd (app R i)) n) c = cut (limit U (psnd (app R i))) c) ∈ U :=
    h.ult.sep_forall_mem hl (P := fun i n =>
      cut (app (psnd (app R i)) n) c = cut (limit U (psnd (app R i))) c)
      (by prove_def) (fun _ _ => cut_limit h _ hc)
  unfold Check
  refine h.ult.ae_and (h.large _ hc) agree ?_
  intro n hn cn e
  refine ⟨lt,fun _ t => (isOrd_of_mem_omega hn).trans t cn,fun i hi => ?_⟩
  rw [← bound i hi]
  have same := cut_iff.1 (e i hi)
  constructor
  · rintro ⟨j,hj,out,t⟩
    exact ⟨j,hj,out,(same j hj).1 t⟩
  · rintro ⟨j,hj,out,t⟩
    exact ⟨j,hj,out,(same j hj).2 t⟩

end
end ReplaySteel.Internal
