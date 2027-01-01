module
public import ReplaySteel.Restrict

@[expose] public section
/-! Numerical bounds on all internal suffixes at once. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V] {a b c d j i n : V}

theorem pair_mono (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V))
    (hc : c ∈ (omega : V)) (hd : d ∈ (omega : V)) (h : a ⊆ c) (g : b ⊆ d) :
    pair a b ⊆ pair c d := by
  have s := addN_mem ha hb
  have t := addN_mem hc hd
  have le := add_mono ha hb hc hd h g
  rcases ((isOrd_of_mem_omega s).subset_iff (isOrd_of_mem_omega t)).1 le with lt|eq
  · exact (isOrd_of_mem_omega (pair_mem hc hd)).1 _ (pair_lt ha hb hc hd lt)
  rw [pair,pair,eq]
  exact add_mono (times_mem t t) ha (times_mem t t) hc (fun _ h => h) h

def limit (n d : V) : V := natRec ∅ (fun _ z => pair (powTwo (succ n)) z) d

@[defn] theorem dtLimit {m : ℕ} {n d : (Fin m → V) → V} (hn : DT n) (hd : DT d) :
    DT fun c => limit (n c) (d c) := by unfold limit pair; prove_def

theorem limit_zero (n : V) : limit n ∅ = ∅ :=
  natRec_empty (H := fun _ z => pair (powTwo (succ n)) z) (by unfold pair; prove_def)

theorem limit_step (hd : d ∈ (omega : V)) (n : V) :
    limit n (succ d) = pair (powTwo (succ n)) (limit n d) :=
  natRec_succ (H := fun _ z => pair (powTwo (succ n)) z) (by unfold pair; prove_def) hd

theorem limit_mem (hn : n ∈ (omega : V)) (hd : d ∈ (omega : V)) :
    limit n d ∈ (omega : V) := by
  refine omega_induction (P := fun i => limit n i ∈ (omega : V)) (by prove_def) ?_ ?_ hd
  · rw [limit_zero]; exact empty_mem_omega
  intro i hi ih
  rw [limit_step hi]
  exact pair_mem (pow_mem (succ_mem_omega hn)) ih

theorem limit_mono (hn : n ∈ (omega : V)) (hd : d ∈ (omega : V)) :
    ∀ i, i ∈ succ d → limit n i ⊆ limit n d := by
  refine omega_induction (P := fun d => ∀ i, i ∈ succ d → limit n i ⊆ limit n d)
    (by prove_def) ?_ ?_ hd
  · intro i hi
    rw [(mem_succ.1 hi).resolve_left (notMem_empty _)]
    exact fun _ h => h
  intro k hk ih i hi
  rcases mem_succ.1 hi with hi|rfl
  · rw [limit_step hk]
    exact fun _ h => pair_grows (pow_mem (succ_mem_omega hn)) (limit_mem hn hk) _ (ih _ hi _ h)
  exact fun _ h => h

theorem key_bound (hn : n ∈ (omega : V)) (hj : j ∈ n) (x : V) :
    columnKey j x ⊆ powTwo (succ n) := by
  have oj := mem_omega_subset hn _ hj
  apply (isOrd_of_mem_omega (pow_mem (succ_mem_omega hn))).1
  apply (below_pow (succ_mem_omega hn) _ (column_mem oj x)).2
  intro i hi b
  have a := (key_spec (succ_mem_omega oj) (w := cut x (succ j))
    (mem_power.2 fun _ t => by rw [cut,mem_sep] at t; exact t.1)).2 i hi
  rcases a.1 b with t|rfl
  · rw [cut,mem_sep] at t
    rcases mem_succ.1 t.1 with t|rfl
    · exact mem_succ.2 (.inl ((isOrd_of_mem_omega hn).trans t hj))
    exact mem_succ.2 (.inl hj)
  exact (succ_lt_iff oj hn).2 hj

theorem suffix_bound (hn : n ∈ (omega : V)) (hj : j ∈ n) (hd : d ∈ (omega : V))
    (t : V) : psnd (stack d j t ∅) ⊆ limit n d := by
  have oj := mem_omega_subset hn _ hj
  refine omega_induction (P := fun i => psnd (stack i j t ∅) ⊆ limit n i)
    (by unfold stack peel pair; prove_def) ?_ ?_ hd
  · rw [stack_zero,psnd_opair,limit_zero]; exact fun _ h => h
  intro i hi ih
  rw [stack_step hi,peel,psnd_opair,limit_step hi]
  exact pair_mono (column_mem oj _) (stack_mem hi oj t empty_mem_omega)
    (pow_mem (succ_mem_omega hn)) (limit_mem hn hi) (key_bound hn hj _) ih

/-- Serialize any internally definable relation on a bounded numerical box. -/
def four (a b c d : V) := pair a (pair b (pair c (pair d ∅)))

@[defn] theorem dtFour {m : ℕ} {a b c d : (Fin m → V) → V}
    (ha : DT a) (hb : DT b) (hc : DT c) (hd : DT d) :
    DT fun x => four (a x) (b x) (c x) (d x) := by unfold four pair; prove_def

theorem four_mem (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V))
    (hc : c ∈ (omega : V)) (hd : d ∈ (omega : V)) : four a b c d ∈ (omega : V) :=
  pair_mem ha (pair_mem hb (pair_mem hc (pair_mem hd empty_mem_omega)))

theorem four_inj {x y z w : V} (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V))
    (hc : c ∈ (omega : V)) (hd : d ∈ (omega : V)) (hx : x ∈ (omega : V))
    (hy : y ∈ (omega : V)) (hz : z ∈ (omega : V)) (hw : w ∈ (omega : V))
    (eq : four a b c d = four x y z w) : a = x ∧ b = y ∧ c = z ∧ d = w := by
  have m := pair_mem hd empty_mem_omega
  have n := pair_mem hw empty_mem_omega
  obtain ⟨e,f⟩ := pair_inj ha (pair_mem hb (pair_mem hc m)) hx (pair_mem hy (pair_mem hz n)) eq
  obtain ⟨g,h⟩ := pair_inj hb (pair_mem hc m) hy (pair_mem hz n) f
  obtain ⟨l,r⟩ := pair_inj hc m hz n h
  exact ⟨e,g,l,(pair_inj hd empty_mem_omega hw empty_mem_omega r).1⟩

theorem four_le {x y z w : V} (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V))
    (hc : c ∈ (omega : V)) (hd : d ∈ (omega : V)) (hx : x ∈ (omega : V))
    (hy : y ∈ (omega : V)) (hz : z ∈ (omega : V)) (hw : w ∈ (omega : V))
    (l : a ⊆ x) (m : b ⊆ y) (r : c ⊆ z) (s : d ⊆ w) : four a b c d ⊆ four x y z w := by
  have u := pair_mem hd empty_mem_omega
  have v := pair_mem hw empty_mem_omega
  exact pair_mono ha (pair_mem hb (pair_mem hc u)) hx (pair_mem hy (pair_mem hz v)) l
    (pair_mono hb (pair_mem hc u) hy (pair_mem hz v) m (pair_mono hc u hz v r
      (pair_mono hd empty_mem_omega hw empty_mem_omega s (fun _ t => t))))

end
end ReplaySteel.Internal.Numerals
