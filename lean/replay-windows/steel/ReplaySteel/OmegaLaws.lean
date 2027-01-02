module
public import ReplaySteel.OmegaBinary
public import Replay.HostRestriction

@[expose] public section
/-! Arithmetic bounds and the ambient probe laws on internal omega. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
variable {V : Type} [L.Structure V] [IsZFC V] {a b : V}

theorem add_self_dbl (ha : a ∈ (omega : V)) : addN a a = dbl a := by
  refine omega_induction (P := fun i => addN i i = dbl i) (by prove_def) ?_ ?_ ha
  · rw [addN_zero,dbl_empty]
  intro i hi ih
  rw [addN_succ,succ_addN hi,ih,dbl_succ hi]

theorem pow_subset (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) (h : a ⊆ b) :
    powTwo a ⊆ powTwo b := by
  intro x hx
  have ox := mem_omega_subset (pow_mem ha) _ hx
  exact (below_pow hb x ox).2 fun i hi t => h i ((below_pow ha x ox).1 hx i hi t)

theorem index_mem_pow (ha : a ∈ (omega : V)) : a ∈ powTwo a :=
  bit_lt ha _ (pow_mem ha) ((single ha _ ha).2 rfl)

theorem next_subset_iff (hb : b ∈ (omega : V)) : succ a ⊆ b ↔ a ∈ b := by
  refine ⟨fun h => h _ (mem_succ.2 (.inr rfl)),fun h i hi => ?_⟩
  rcases mem_succ.1 hi with t|rfl
  · exact (isOrd_of_mem_omega hb).1 _ h _ t
  exact h

theorem twice_subset_pow (ha : a ∈ (omega : V)) : addN a a ⊆ powTwo a := by
  rcases omega_cases ha with rfl|⟨i,hi,rfl⟩
  · rw [addN_zero]
    exact fun _ h => (notMem_empty _ h).elim
  have h := (next_subset_iff (pow_mem hi)).2 (index_mem_pow hi)
  rw [pow_succ hi,← add_self_dbl (pow_mem hi)]
  exact add_mono ha ha (pow_mem hi) (pow_mem hi) h h

/-- At each step the old bound can absorb another copy of the multiplicand. -/
theorem product_subset_pow (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) :
    times a b ⊆ powTwo (addN a b) := by
  refine omega_induction (P := fun i => times a i ⊆ powTwo (addN a i)) (by prove_def) ?_ ?_ hb
  · rw [times_zero]
    exact fun _ h => (notMem_empty _ h).elim
  intro i hi ih
  have s := addN_mem ha hi
  have p := pow_mem s
  rw [times_succ _ hi,addN_succ,pow_succ s,← add_self_dbl p]
  exact add_mono (times_mem ha hi) ha p p ih
    (fun _ t => (isOrd_of_mem_omega p).1 _ (index_mem_pow s) _ (subset_addN _ _ _ t))

theorem probe_basic (V : Type) [L.Structure V] [IsZFC V] : (probe V).ambient.Basic := by
  refine ⟨fun x e => succ_ne_empty x.val (congrArg NatObj.val e),
    fun _ _ e => NatObj.ext (succ_inj (congrArg NatObj.val e)),?_,
    fun x => NatObj.ext (addN_zero x.val),fun x y => NatObj.ext (addN_succ x.val y.val),
    fun x => NatObj.ext (times_zero x.val),fun x y => NatObj.ext (times_succ x.val y.mem),
    fun _ _ t => (notMem_empty _ t).elim,fun _ y => next_subset_iff y.mem,
    NatObj.ext pow_zero,fun x => NatObj.ext ((pow_succ x.mem).trans
      (add_self_dbl (pow_mem x.mem)).symm),?_,?_⟩
  · intro x nz
    rcases omega_cases x.mem with e|⟨i,hi,e⟩
    · exact (nz (NatObj.ext e)).elim
    exact ⟨⟨i,hi⟩,NatObj.ext e.symm⟩
  · intro x
    change digitN ⟨_,addN_mem x.mem x.mem⟩ zero = false ∧
      digitN (next ⟨_,addN_mem x.mem x.mem⟩) zero = true
    rw [Bool.eq_false_iff,Ne,digit_true,digit_true]
    change ¬ Bit (addN x.val x.val) ∅ ∧ Bit (succ (addN x.val x.val)) ∅
    rw [add_self_dbl x.mem,bit_zero,bit_zero]
    exact ⟨fun h => h (dbl_mem_evs x.mem),succ_dbl_notMem_evs x.mem⟩
  intro x i
  change digitN ⟨_,addN_mem x.mem x.mem⟩ (next i) = digitN x i ∧
    digitN (next ⟨_,addN_mem x.mem x.mem⟩) (next i) = digitN x i
  constructor <;> apply Bool.eq_iff_iff.mpr <;> rw [digit_true,digit_true]
  · change Bit (addN x.val x.val) (succ i.val) ↔ Bit x.val i.val
    rw [add_self_dbl x.mem,bit_succ _ i.mem,half_eq x.mem (.inl rfl)]
  change Bit (succ (addN x.val x.val)) (succ i.val) ↔ Bit x.val i.val
  rw [add_self_dbl x.mem,bit_succ _ i.mem,half_eq x.mem (.inr rfl)]

theorem probe_laws (V : Type) [L.Structure V] [IsZFC V] : (probe V).Laws := by
  have bound (x y : NatObj V) : addN x.val y.val ⊆ powTwo (max x y).val :=
    fun _ h => twice_subset_pow (max x y).mem _
      (add_mono x.mem y.mem (max x y).mem (max x y).mem (le_max_left x y) (le_max_right x y) _ h)
  refine ⟨probe_basic V,fun {x y} => pow_subset x.mem y.mem,?_,?_⟩
  · intro x y i hi
    have h := pow_mem (max x y).mem
    exact (isOrd_of_mem_omega (pow_mem h)).1 _ (index_mem_pow h) _ (bound x y i hi)
  intro x y i hi
  exact pow_subset (addN_mem x.mem y.mem) (pow_mem (max x y).mem) (bound x y) _
    (product_subset_pow x.mem y.mem i hi)

end ReplaySteel.Internal.Numerals
