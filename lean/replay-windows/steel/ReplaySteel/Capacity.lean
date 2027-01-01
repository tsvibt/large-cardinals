module
public import ReplaySteel.TableClosed

@[expose] public section
/-! A capacity for all table and strategy queries at the given depth.
Section witnesses themselves can have high bits beyond this capacity. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V] {n d j a b p q : NatObj V}

def ceiling (n d : NatObj V) : NatObj V :=
  ⟨_,pair_mem n.mem (limit_mem n.mem (succ_mem_omega (succ_mem_omega d.mem)))⟩

def capacity (n d : NatObj V) : NatObj V :=
  next ⟨_,addN_mem (ceiling n d).mem (pow_mem (succ_mem_omega n.mem))⟩

theorem pack_bound (hj : j < n) (d : NatObj V) (t : V) :
    pair j.val (pack d.val j.val t ∅) ∈ (capacity n d).val := by
  have hn := n.mem
  have u := pow_mem (succ_mem_omega hn)
  have m := limit_mem hn d.mem
  have m' := limit_mem hn (succ_mem_omega d.mem)
  have s := stack_mem d.mem j.mem t empty_mem_omega
  have small : pack d.val j.val t ∅ ⊆ limit n.val (succ (succ d.val)) := by
    rw [limit_step (succ_mem_omega d.mem)]
    exact pair_mono (column_mem j.mem _) (pair_mem (column_mem j.mem _) s) u m'
      (key_bound hn hj _) (by
        rw [limit_step d.mem]
        exact pair_mono (column_mem j.mem _) s u m (key_bound hn hj _)
          (suffix_bound hn hj d.mem t))
  have le : pair j.val (pack d.val j.val t ∅) ⊆ (ceiling n d).val :=
    pair_mono j.mem (pack_mem d.mem j.mem t empty_mem_omega) hn
      (limit_mem hn (succ_mem_omega (succ_mem_omega d.mem))) (n.ord.1 _ hj) small
  exact ((isOrd_of_mem_omega (pair_mem j.mem (pack_mem d.mem j.mem t empty_mem_omega))).mem_succ_iff
    (isOrd_of_mem_omega (addN_mem (ceiling n d).mem u))).2 fun _ h =>
      subset_addN _ _ _ (le _ h)

theorem strategy_bound (d : NatObj V) (w i : NatObj V) (hi : i ≤ n) :
    prefixKey w i < capacity n d := by
  have h : (prefixKey w i).val ∈ powTwo (succ n.val) := by
    apply (below_pow (succ_mem_omega n.mem) _ (prefixKey w i).mem).2
    intro l hl b
    rcases (prefix_bit w i ⟨l,hl⟩).1 b with t|e
    · exact mem_succ.2 (.inl (hi _ t.1))
    exact ((isOrd_of_mem_omega hl).mem_succ_iff n.ord).2
      (show (⟨l,hl⟩ : NatObj V) ≤ n from e.symm ▸ hi)
  have sub : powTwo (succ n.val) ⊆ addN (ceiling n d).val (powTwo (succ n.val)) := by
    rw [add_comm (ceiling n d).mem (pow_mem (succ_mem_omega n.mem))]
    exact subset_addN _ _
  exact mem_succ.2 (.inl (sub _ h))

theorem low_eq {k : NatObj V} (e : prefixKey a k = prefixKey b k) (i : NatObj V)
    (hi : i < k) : (probe V).digit a i = (probe V).digit b i := by
  change (binary V).key a k = (binary V).key b k at e
  rw [← (binary V).low a k i hi,e,(binary V).low b k i hi]

theorem policy_congr {s σ : V} (ha : PolicyCode n s σ a)
    (e : prefixKey a (capacity n d) = prefixKey b (capacity n d)) : PolicyCode n s σ b := by
  have lt : zero < capacity n d := (isOrd_empty.mem_succ_iff
    (isOrd_of_mem_omega (addN_mem (ceiling n d).mem (pow_mem (succ_mem_omega n.mem))))).2
      fun _ t => (notMem_empty _ t).elim
  have side := low_eq e zero lt
  refine ⟨by rw [← side]; exact ha.1,?_⟩
  intro w j hj
  rw [← side,← ha.2 w j hj]
  unfold Binary.move
  have le : (if (probe V).digit a zero then j else next j) ≤ n := by
    split
    · exact le_of_lt hj
    exact next_le hj
  exact iff_of_eq (congrArg (· = true) (low_eq e _ (strategy_bound d w _ le)).symm)

theorem output_congr (e : prefixKey p (capacity n d) = prefixKey q (capacity n d))
    (u : NatObj V) (r : V) : OutputDigits d n p u r ↔ OutputDigits d n q u r := by
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  let i : NatObj V := ⟨_,pair_mem j.mem (pack_mem d.mem j.mem (app r j.val) empty_mem_omega)⟩
  have t := low_eq e i (pack_bound hj d _)
  exact iff_congr Iff.rfl ((digit_true p i).symm.trans
    ((iff_of_eq (congrArg (· = true) t)).trans (digit_true q i)))

end
end ReplaySteel.Internal.Numerals
