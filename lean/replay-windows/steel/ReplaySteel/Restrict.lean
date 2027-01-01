module
public import ReplaySteel.ColumnView

@[expose] public section
/-! Prefix restriction is a function of the packed tail at a fixed
internal length. The argument cancels an arbitrary suffix accumulator. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V] {j k d r p a b c e : V}

theorem pair_inj (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) (hc : c ∈ (omega : V))
    (he : e ∈ (omega : V)) (eq : pair a b = pair c e) : a = c ∧ b = e := by
  have left := addresses.left a b c e ha hb hc he (by rw [addr_eq ha hb,addr_eq hc he,eq])
  subst c
  refine ⟨rfl,?_⟩
  rcases (isOrd_of_mem_omega hb).trichotomy (isOrd_of_mem_omega he) with lt|t|lt
  · exact (mem_irrefl _ (eq ▸ pair_lt ha hb ha he (addN_mem_addN lt))).elim
  · exact t
  exact (mem_irrefl _ (eq ▸ pair_lt ha he ha hb (addN_mem_addN lt))).elim

theorem restrict_column (hj : j ∈ (omega : V)) (sub : succ k ⊆ succ j)
    (h : columnKey j (cut a (succ j)) = columnKey j (cut b (succ j))) :
    columnKey k (cut a (succ k)) = columnKey k (cut b (succ k)) := by
  have idem (x n : V) : cut (cut x n) n = cut x n := by
    apply SetModel.ext
    intro i
    rw [cut,mem_sep,cut,mem_sep]
    tauto
  rw [columnKey,columnKey,idem,idem] at h
  have ok (x : V) : cut x (succ j) ∈ power (succ j) :=
    mem_power.2 fun _ t => by rw [cut,mem_sep] at t; exact t.1
  have eq := (key_inj (succ_mem_omega hj) (succ_mem_omega hj) (ok a) (ok b) h).2
  exact congrArg _ (cut_iff.2 fun i hi => cut_iff.1 eq i (sub _ hi))

theorem unpush (hd : d ∈ (omega : V)) (h : r ∈ states (succ d)) :
    ∃ q, q ∈ states d ∧ ∃ x, r = push q x := by
  rw [states,natRec_succ (H := extendStates) (by unfold extendStates; prove_def) hd,
    extendStates,mem_bigU] at h
  obtain ⟨q,hq,t⟩ := h
  rw [mem_repl] at t
  obtain ⟨x,_,e⟩ := t
  exact ⟨q,hq,x,e⟩

def suffix (d j r z : V) := psnd (stack d j (app r j) z)

@[defn] theorem dtSuffix {m : ℕ} {d j r z : (Fin m → V) → V}
    (hd : DT d) (hj : DT j) (hr : DT r) (hz : DT z) :
    DT fun c => suffix (d c) (j c) (r c) (z c) := by
  unfold suffix stack peel pair
  prove_def

theorem suffix_push (hd : d ∈ (omega : V)) (hj : j ∈ (omega : V)) (r x z : V) :
    suffix (succ d) j (push r x) z =
      suffix d j r (pair (columnKey j (cut x (succ j))) z) := by
  rw [suffix,push,app_lam hj,stack_push hd]
  rfl

theorem cancel_restrict (hd : d ∈ (omega : V)) (hj : j ∈ (omega : V))
    (hk : k ∈ (omega : V)) (sub : succ k ⊆ succ j) :
    ∀ r p, r ∈ states d → p ∈ states d → ∀ a b, a ∈ (omega : V) → b ∈ (omega : V) →
      suffix d j r a = suffix d j p b →
        a = b ∧ ∀ z, suffix d k r z = suffix d k p z := by
  refine omega_induction (P := fun d =>
    ∀ r p, r ∈ states d → p ∈ states d → ∀ a b, a ∈ (omega : V) → b ∈ (omega : V) →
      suffix d j r a = suffix d j p b →
        a = b ∧ ∀ z, suffix d k r z = suffix d k p z) (by prove_def) ?_ ?_ hd
  · intro r p _ _ a b _ _ eq
    simp only [suffix,stack_zero,psnd_opair] at eq ⊢
    exact ⟨eq,fun _ => trivial⟩
  intro i hi ih r p hr hp a b ha hb eq
  obtain ⟨r',hr',x,rfl⟩ := unpush hi hr
  obtain ⟨p',hp',y,rfl⟩ := unpush hi hp
  rw [suffix_push hi hj,suffix_push hi hj] at eq
  obtain ⟨last,rest⟩ := ih r' p' hr' hp' _ _ (pair_mem (column_mem hj _) ha)
    (pair_mem (column_mem hj _) hb) eq
  obtain ⟨h,e⟩ := pair_inj (column_mem hj _) ha (column_mem hj _) hb last
  refine ⟨e,fun z => ?_⟩
  rw [suffix_push hi hk,suffix_push hi hk,restrict_column hj sub h,rest]

theorem restrict_suffix (hd : d ∈ (omega : V)) (hj : j ∈ (omega : V))
    (hk : k ∈ (omega : V)) (sub : succ k ⊆ succ j) (hr : r ∈ states d) (hp : p ∈ states d)
    (eq : suffix d j r ∅ = suffix d j p ∅) : suffix d k r ∅ = suffix d k p ∅ :=
  (cancel_restrict hd hj hk sub _ _ hr hp _ _ empty_mem_omega empty_mem_omega eq).2 ∅

end
end ReplaySteel.Internal.Numerals
