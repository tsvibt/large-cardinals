module
public import Replay.DecodeGame
public import Replay.Unfold

@[expose] public section

/-! Finite bitsets for the standard certificate. Prefix keys bound all
addresses independently of the numerical representatives of words.
A marked set is serialized exactly, including the absence of marks
at every address outside the chosen finite range. -/
set_option autoImplicit false
namespace Replay.Host.Natural
open Product.Family
noncomputable section

private theorem pairing : standard.Pairing :=
  standardBinary.pairing standardInduction standardLaws

theorem pack_bound {m n : ℕ} {xs : List ℕ}
    (hlen : xs.length ≤ n) (h : ∀ x ∈ xs, x ≤ m) :
    standard.pack xs ≤ standard.pack (List.replicate n m) := by
  induction xs generalizing n with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases n with
    | zero => simp at hlen
    | succ n =>
      rw [List.replicate_succ]
      obtain ⟨hx,hxs⟩ := List.forall_mem_cons.mp h
      exact pairing.mono hx (ih (Nat.le_of_succ_le_succ hlen) hxs)

/-- An upper bound for the length, the side bit key, and all word and policy keys. -/
def fieldBound (F : Format standardBinary) : ℕ :=
  F.d + 4 + 2^(F.N+1) + 2^(F.cap+1)

/-- Common exclusive bound for addresses in any of the three ledgers. -/
def limit (F : Format standardBinary) : ℕ :=
  let m := fieldBound F
  max (standard.pair m m) (standard.pack (List.replicate (F.d+4) m)) + 1

private theorem small_le (F : Format standardBinary) : F.d + 4 ≤ fieldBound F :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

private theorem cap_le (F : Format standardBinary) (w : ℕ) :
    standardBinary.key w F.cap ≤ fieldBound F := by
  have ht : standardBinary.key w F.cap < 2^(F.cap+1) := (standardKey_range w _).2
  exact ht.le.trans (Nat.le_add_left _ _)

private theorem word_le (F : Format standardBinary) (w : ℕ) :
    standardBinary.key w F.N ≤ fieldBound F := by
  have ht : standardBinary.key w F.N < 2^(F.N+1) := (standardKey_range w _).2
  exact ht.le.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem ticket_lt (F : Format standardBinary) (p a : ℕ) :
    standard.pair (standardBinary.key p F.cap) (standardBinary.key a F.cap) < limit F :=
  Nat.lt_succ_of_le ((pairing.mono (cap_le F p) (cap_le F a)).trans (le_max_left _ _))

theorem row_lt (F : Format standardBinary) (a u : ℕ) :
    standard.pair (standardBinary.key a (standard.ops.next standard.ops.base))
      (standardBinary.key u F.N) < limit F := by
  have ha : standardBinary.key a (standard.ops.next standard.ops.base) ≤ fieldBound F := by
    have ht : standardBinary.key a (standard.ops.next standard.ops.base) < 4 :=
      (standardKey_range a 1).2
    exact ht.le.trans ((Nat.le_add_left _ _).trans (small_le F))
  exact Nat.lt_succ_of_le ((pairing.mono ha (word_le F u)).trans (le_max_left _ _))

theorem saved_lt (F : Format standardBinary) (p a w : ℕ) (zs : List ℕ)
    (hz : zs.length < F.d) :
    standard.pack (Format.num standard zs.length :: standardBinary.key p F.cap ::
      standardBinary.key a F.cap :: standardBinary.key w F.N ::
      zs.map (fun z => standardBinary.key z F.N)) < limit F := by
  apply Nat.lt_succ_of_le
  refine le_trans (pack_bound ?_ ?_) (le_max_right _ _)
  · simp only [List.length_cons,List.length_map]
    omega
  · simp only [List.forall_mem_cons,List.forall_mem_map,standard_num]
    refine ⟨?_,cap_le F p,cap_le F a,word_le F w,fun z _ => word_le F z⟩
    exact hz.le.trans ((Nat.le_add_right _ _).trans (small_le F))

private theorem bit_lt {n b i : ℕ} (hb : b < 2^n) (hi : standard.digit b i = true) :
    i < n := by
  apply lt_of_not_ge
  intro h
  have hlt := hb.trans_le (Nat.pow_le_pow_right (by decide) h)
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow hlt).symm.trans hi)

theorem bitset (n : ℕ) (D : ℕ → Prop) (h : ∀ i, D i → i < n) :
    ∃ b < 2^n, ∀ i, standard.digit b i = true ↔ D i := by
  classical
  obtain ⟨b,hb,hbits⟩ := word_binary (n := n) (fun i => decide (D i.val))
  refine ⟨b,hb,fun i => ?_⟩
  by_cases hi : i < n
  · change Clock.digits n b ⟨i,hi⟩ = true ↔ D i
    rw [hbits]
    simp
  exact iff_of_false (fun e => hi (bit_lt hb e)) (fun e => hi (h i e))

theorem insert_bit {F : Format standardBinary} {b i : ℕ}
    (hb : b < 2^limit F) (hi : i < limit F) :
    ∃ c < 2^limit F, Format.old standard b c ∧ standard.digit c i = true ∧
      ∀ j, standard.digit c j = true → j = i ∨ standard.digit b j = true := by
  obtain ⟨c,hc,he⟩ := bitset (limit F) (fun j => j = i ∨ standard.digit b j = true)
    (fun _ hj => hj.elim (fun e => e.symm ▸ hi) (bit_lt hb))
  exact ⟨c,hc,fun j hj => (he j).mpr (.inr hj),(he i).mpr (.inl rfl),fun j => (he j).mp⟩

/-- The marked tape can encode an arbitrary bounded predicate on positions.
Equal addresses recover the budget and all four record fields. -/
theorem mark_iff (F : Format standardBinary) (K : ℕ) (P : ℕ → Record ℕ → Prop)
    (h : ∀ k s, P k s → k ≤ K ∧ s.time ≤ F.N ∧ s.book < 2^limit F ∧
      s.saves < 2^limit F ∧ s.rows < 2^limit F) :
    ∃ V, ∀ k s, F.marked V k s ↔ P k s := by
  let addr (k : ℕ) (s : Record ℕ) := standard.pack [F.N,F.cap,k,s.time,s.book,s.saves,s.rows]
  let D (i : ℕ) := ∃ k s, P k s ∧ addr k s = i
  let m := F.N + F.cap + K + 2^limit F
  have hd : ∀ i, D i → i < standard.pack (List.replicate 7 m) + 1 := by
    rintro _ ⟨k,s,hp,rfl⟩
    obtain ⟨hk,ht,hb,hs,hr⟩ := h k s hp
    apply Nat.lt_succ_of_le
    apply pack_bound le_rfl
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,m]
    omega
  obtain ⟨V,_,he⟩ := bitset _ D hd
  refine ⟨V,fun k s => (he (addr k s)).trans ?_⟩
  constructor
  · rintro ⟨j,t,hp,eq⟩
    unfold addr at eq
    have e := Binary.pack_inj pairing (by rfl) eq
    cases t
    cases s
    simp only [List.cons.injEq,true_and,and_true] at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e
    exact hp
  · exact fun hp => ⟨k,s,hp,rfl⟩

end
end Replay.Host.Natural
