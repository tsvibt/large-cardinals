module
public import ReplaySteel.ViewTable

@[expose] public section
/-! The host tables grow on the left. Actual plays grow on the right. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V] {h d i j r : V}

theorem suffix_zero (j r z : V) : suffix ∅ j r z = z := by
  rw [suffix,stack_zero,psnd_opair]

theorem blank_state : ∃ r : V, r ∈ states (∅ : V) := by
  have e : (∅ : V) ∈ power (omega : V) := mem_power.2 fun _ h => (notMem_empty _ h).elim
  exact ⟨_,start_mem e e⟩

theorem stream (x : V) : word (omega : V) x ∈ power (omega : V) := word_mem _ _

theorem stream_key (hj : j ∈ (omega : V)) (x : V) :
    columnKey j (cut (word (omega : V) x) (succ j)) = prefixNumber x j := by
  have e : cut (word (omega : V) x) (succ j) = word (succ j) x := by
    apply SetModel.ext
    intro i
    rw [cut,mem_sep,word,mem_sep,word,mem_sep]
    exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t =>
      ⟨t.1,mem_omega_subset (succ_mem_omega hj) _ t.1,t.2⟩⟩
  rw [columnKey,e]
  have a : cut (word (succ j) x) (succ j) = word (succ j) x := by
    apply SetModel.ext
    intro i
    rw [cut,mem_sep]
    exact and_iff_right_of_imp (mem_power.1 (word_mem _ _) i)
  rw [a]
  rfl

theorem prepend (hi : i ∈ (omega : V)) (x : V) :
    ∀ r, r ∈ states i → ∃ p, p ∈ states (succ i) ∧
      ∀ j, j ∈ (omega : V) → ∀ z, suffix (succ i) j p z =
        pair (prefixNumber x j) (suffix i j r z) := by
  refine omega_induction (P := fun i => ∀ r, r ∈ states i → ∃ p, p ∈ states (succ i) ∧
    ∀ j, j ∈ (omega : V) → ∀ z, suffix (succ i) j p z =
      pair (prefixNumber x j) (suffix i j r z)) (by unfold pair; prove_def) ?_ ?_ hi
  · intro r hr
    refine ⟨_,push_mem empty_mem_omega hr (stream x),fun j hj z => ?_⟩
    rw [suffix_push empty_mem_omega hj,stream_key hj,suffix_zero,suffix_zero]
  intro k hk ih r hr
  rw [states,natRec_succ (H := extendStates) (by unfold extendStates; prove_def) hk,
    extendStates,mem_bigU] at hr
  obtain ⟨q,hq,t⟩ := hr
  rw [mem_repl] at t
  obtain ⟨y,hy,rfl⟩ := t
  obtain ⟨p,hp,e⟩ := ih q hq
  refine ⟨_,push_mem (succ_mem_omega hk) hp hy,fun j hj z => ?_⟩
  rw [suffix_push (succ_mem_omega hk) hj,suffix_push hk hj,e _ hj]

theorem suffix_mem (hi : i ∈ (omega : V)) (hj : j ∈ (omega : V)) (r : V) :
    suffix i j r ∅ ∈ (omega : V) := stack_mem hi hj _ empty_mem_omega

theorem prefix_mem (hj : j ∈ (omega : V)) (x : V) :
    prefixNumber x j ∈ (omega : V) :=
  (key_spec (succ_mem_omega hj) (word_mem _ _)).1

theorem suffix_le (hh : h ∈ (omega : V)) (hd : d ∈ (omega : V)) (hi : i ∈ succ d)
    (r : V) : suffix i h r ∅ ⊆ limit (succ h) d :=
  fun _ t => limit_mono (succ_mem_omega hh) hd _ hi _
    (suffix_bound (succ_mem_omega hh) (mem_succ.2 (.inr rfl))
      (mem_omega_subset (succ_mem_omega hd) _ hi) (app r h) _ t)

def appended (i h r x : V) := suffix i h r (pair (prefixNumber x h) ∅)

theorem appended_eq (hi : i ∈ (omega : V)) (hh : h ∈ (omega : V)) (r x : V) :
    appended i h r x = suffix (succ i) h (push r (word omega x)) ∅ := by
  rw [suffix_push hi hh,stream_key hh]
  rfl

end
end ReplaySteel.Internal.Numerals
