module
public import ReplaySteel.Binary

@[expose] public section

/-! An internal policy is the set of positive (index, observed word)
entries. We use 0 for A and 1 for B. -/

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal
noncomputable section
open Classical
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {m : ℕ}

def obs (s j : V) : V := if s = ∅ then j else succ j

@[defn] theorem dtObs {s j : (Fin m → V) → V} (hs : DT s) (hj : DT j) :
    DT fun c => obs (s c) (j c) := by unfold obs; prove_def

def entries (s n : V) : V :=
  bigU n fun j => repl (power (obs s j)) fun w => opair j w

theorem entry_iff {s j w n : V} :
    opair j w ∈ entries s n ↔ j ∈ n ∧ w ⊆ obs s j := by
  rw [entries,mem_bigU]
  constructor
  · rintro ⟨i,hi,h⟩
    rw [mem_repl] at h
    obtain ⟨u,hu,e⟩ := h
    obtain ⟨rfl,rfl⟩ := opair_inj.1 e
    exact ⟨hi,mem_power.1 hu⟩
  · rintro ⟨hj,hw⟩
    exact ⟨j,hj,mem_repl_of_mem (mem_power.2 hw)⟩

def reply (s σ n a : V) : V :=
  sep n fun j => opair j (cut a (obs s j)) ∈ σ

theorem reply_mem (s σ n a : V) : reply s σ n a ∈ power n :=
  mem_power.2 fun _ h => by rw [reply,mem_sep] at h; exact h.1

def decode (s g : V) : V :=
  sep (entries s omega) fun t => pfst t ∈ readBits (app g (writeBits (psnd t)))

theorem decode_policy (s g : V) : decode s g ⊆ entries s omega := by
  intro t ht
  rw [decode,mem_sep (by unfold writeBits; prove_def)] at ht
  exact ht.1

def Causal (s g : V) : Prop :=
  IsFunc g (Rl V) (Rl V) ∧ ∀ x y j, x ∈ Rl V → y ∈ Rl V → j ∈ (omega : V) →
    rst x (obs s j) = rst y (obs s j) → app (app g x) j = app (app g y) j

theorem decode_reply {s g : V} (hg : Causal s g) (a : V) :
    reply s (decode s g) omega a = readBits (app g (writeBits a)) := by
  apply SetModel.ext
  intro j
  rw [reply,mem_sep]
  by_cases hj : j ∈ (omega : V)
  · have ho : obs s j ∈ (omega : V) := by
      unfold obs
      split
      · exact hj
      · exact succ_mem_omega hj
    have sub : cut a (obs s j) ⊆ obs s j := fun _ h => by rw [cut,mem_sep] at h; exact h.1
    have agree : cut (cut a (obs s j)) (obs s j) = cut a (obs s j) := by
      apply cut_iff.2
      intro i hi
      rw [cut,mem_sep,and_iff_right hi]
    have eq := hg.2 _ _ j (write_mem _) (write_mem _) hj (write_rst ho agree)
    rw [and_iff_right hj,decode,mem_sep (by unfold writeBits; prove_def),
      and_iff_right (entry_iff.2 ⟨hj,sub⟩),pfst_opair,psnd_opair,
      readBits,readBits,mem_sep,mem_sep,eq]
  · rw [readBits,mem_sep]
    exact iff_of_false (fun h => hj h.1) (fun h => hj h.1)

/-- No padding convention enters the finite policy. Restricting its
positive graph commutes with applying it, even for nonstandard n. -/
theorem restrict_reply {n : V} (hn : n ∈ (omega : V)) (s σ a : V) :
    reply s (σ ∩ entries s n) n (cut a n) = cut (reply s σ omega a) n := by
  apply SetModel.ext
  intro j
  conv_rhs => rw [cut,mem_sep]
  rw [reply,mem_sep]
  apply and_congr_right
  intro hj
  have sub : obs s j ⊆ n := by
    unfold obs
    split
    · exact fun _ hi => (isOrd_of_mem_omega hn).trans hi hj
    intro i hi
    rcases mem_succ.1 hi with hi | rfl
    · exact (isOrd_of_mem_omega hn).trans hi hj
    · exact hj
  have agree : cut (cut a n) (obs s j) = cut a (obs s j) := by
    apply cut_iff.2
    intro i hi
    rw [cut,mem_sep,and_iff_right (sub i hi)]
  have small : cut a (obs s j) ⊆ obs s j := fun _ h => by rw [cut,mem_sep] at h; exact h.1
  rw [agree,mem_inter,and_iff_left (entry_iff.2 ⟨hj,small⟩),reply,mem_sep,
    and_iff_right (mem_omega_subset hn j hj)]

/-- Determinacy for the model's binary tables. Both policy witnesses
are sets of the model, and the opponent ranges over its full power set. -/
theorem binary_causal {f d : V} (hf : WoodinSequence f) (hd : d ∈ (omega : V)) (P : V) :
    (∃ σ, σ ⊆ entries ∅ omega ∧ ∀ b, b ∈ power (omega : V) →
      payoff P d (reply ∅ σ omega b) b) ∨
    (∃ σ, σ ⊆ entries (succ ∅) omega ∧ ∀ a, a ∈ power (omega : V) →
      ¬ payoff P d a (reply (succ ∅) σ omega a)) := by
  rcases causal hf (marks P d) (pattern d) hd with ⟨g,hg,win⟩ | ⟨g,hg,win⟩
  · have c : Causal ∅ g := by
      refine ⟨hg.1,fun x y j hx hy hj e => ?_⟩
      rw [obs,ite_eq_left rfl] at e
      exact app_eq_of_rst (hg.1.app_mem hy) (hg.1.app_mem hx) hj (hg.2 x y j hx hy hj e)
    refine .inl ⟨_,decode_policy ∅ g,fun b hb => ?_⟩
    have h := (joint_payoff (P := P) hd (hg.1.app_mem (write_mem b)) (write_mem b)).1
      (win _ (write_mem b))
    rwa [read_write hb,← decode_reply c] at h
  · have c : Causal (succ ∅) g := by
      refine ⟨hg.1,fun x y j hx hy hj e => ?_⟩
      rw [obs,ite_eq_right (succ_ne_empty _)] at e
      exact app_eq_of_rst (hg.1.app_mem hy) (hg.1.app_mem hx) hj
        (hg.2 x y _ hx hy (succ_mem_omega hj) e)
    refine .inr ⟨_,decode_policy (succ ∅) g,fun a ha => ?_⟩
    have h := (joint_payoff (P := P) hd (write_mem a) (hg.1.app_mem (write_mem a))).not.1
      (win _ (write_mem a))
    rwa [read_write ha,← decode_reply c] at h

end
end ReplaySteel.Internal
