module
public import ReplaySteel.Columns
public import ReplaySteel.Internal

@[expose] public section

/-! A binary minimax recursion on the model's finite tuples of binary
streams. The length k counts tail columns already played, starting at zero.
The i remaining columns are quantified from the outside in. -/

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {m : ℕ}

def Often (w : V) : Prop :=
  ∀ i, i ∈ (omega : V) → ∃ j, j ∈ w ∧ i ∈ j

@[defn] theorem dpOften {w : (Fin m → V) → V} (hw : DT w) :
    DP fun c => Often (w c) := by unfold Often; prove_def

private theorem succ_lt {i j : V} (hj : j ∈ (omega : V)) (h : i ∈ j) :
    succ i ∈ succ j := by
  have o := isOrd_of_mem_omega hj
  refine ((o.mem h).succ.mem_succ_iff o).2 fun z hz => ?_
  rcases mem_succ.1 hz with hz | rfl
  · exact o.trans hz h
  · exact h

theorem recurrence {P d x : V} (hd : d ∈ (omega : V)) (hx : x ∈ Rl V) :
    x ∈ recurring (marks P d) ↔ Often (output P (unpack d x)) := by
  rw [recurring,mem_sep,and_iff_right hx]
  constructor
  · intro h i hi
    obtain ⟨n,hn,b,mk⟩ := h _ (span_spec hd (succ_mem_omega hi)).1
    obtain ⟨j,hj,rfl⟩ := (mark_iff hd hx hn).1 mk
    have hj' : j ∈ (omega : V) := by rw [output,mem_sep] at hj; exact hj.1
    refine ⟨j,hj,?_⟩
    rcases (isOrd_of_mem_omega hi).mem_or_subset (isOrd_of_mem_omega hj') with hlt | sub
    · exact hlt
    rcases ((isOrd_of_mem_omega hj').subset_iff (isOrd_of_mem_omega hi)).1 sub with lt | rfl
    · exact (mem_asymm b (span_lt hd (succ_mem_omega hi) (succ_lt hi lt))).elim
    · exact (mem_irrefl _ b).elim
  · intro h i hi
    obtain ⟨j,hj,lt⟩ := h i hi
    have hj' : j ∈ (omega : V) := by rw [output,mem_sep] at hj; exact hj.1
    obtain ⟨hs,sub⟩ := span_spec hd (succ_mem_omega hj')
    exact ⟨_,hs,sub i (mem_succ.2 (.inl lt)),(mark_at hd hx hj').2 hj⟩

def extendStates (_ S : V) : V :=
  bigU S fun p => repl (power (omega : V)) fun a => push p a

def states (k : V) : V :=
  natRec (bigU (power (omega : V)) fun a => repl (power (omega : V)) fun b => start a b) extendStates k

@[defn] theorem dtStates {k : (Fin m → V) → V} (hk : DT k) :
    DT fun c => states (k c) := by unfold states extendStates; prove_def

theorem start_mem {a b : V} (ha : a ∈ power (omega : V)) (hb : b ∈ power (omega : V)) :
    start a b ∈ states (∅ : V) := by
  rw [states,natRec_empty (H := extendStates) (by unfold extendStates; prove_def),mem_bigU]
  exact ⟨a,ha,mem_repl_of_mem hb⟩

theorem push_mem {k p a : V} (hk : k ∈ (omega : V)) (hp : p ∈ states k)
    (ha : a ∈ power (omega : V)) : push p a ∈ states (succ k) := by
  rw [states,natRec_succ (H := extendStates) (by unfold extendStates; prove_def) hk,
    extendStates,mem_bigU]
  exact ⟨p,hp,mem_repl_of_mem ha⟩

theorem unpack_mem {k : V} (hk : k ∈ (omega : V)) : ∀ r, r ∈ Rl V → unpack k r ∈ states k := by
  refine omega_induction (P := fun i => ∀ r, r ∈ Rl V → unpack i r ∈ states i)
    (by prove_def) ?_ ?_ hk
  · intro r hr
    rw [unpack_zero hr]
    exact start_mem (read_mem _) (read_mem _)
  intro i hi ih r hr
  rw [unpack_step hr hi]
  exact push_mem hi (ih _ (evn_mem hr)) (read_mem _)

/-- Binary positions remember how many tail moves have already been made. -/
def positions (V : Type u) [L.Structure V] [IsZFC V] : V :=
  bigU omega fun k => repl (states k) fun p => opair k p

theorem pos_mem {k p : V} (hk : k ∈ (omega : V)) (hp : p ∈ states k) :
    opair k p ∈ positions V := by
  rw [positions,mem_bigU]
  exact ⟨k,hk,mem_repl_of_mem hp⟩

def move (_ S : V) : V := sep (positions V) fun t =>
  (pfst t ∈ (evs : V) ∧ ∃ a, a ∈ power (omega : V) ∧ opair (succ (pfst t)) (push (psnd t) a) ∈ S) ∨
  (pfst t ∉ (evs : V) ∧ ∀ a, a ∈ power (omega : V) → opair (succ (pfst t)) (push (psnd t) a) ∈ S)

def binary (P i : V) : V :=
  natRec (sep (positions V) fun t => Often (output P (psnd t))) move i

@[defn] theorem dtBinary {P i : (Fin m → V) → V} (hP : DT P) (hi : DT i) :
    DT fun c => binary (P c) (i c) := by unfold binary move; prove_def

theorem binary_zero {P k p : V} (hk : k ∈ (omega : V)) (hp : p ∈ states k) :
    opair k p ∈ binary P ∅ ↔ Often (output P p) := by
  rw [binary,natRec_empty (H := move) (by unfold move; prove_def),mem_sep,
    and_iff_right (pos_mem hk hp),psnd_opair]

theorem binary_step {P k p i : V} (hk : k ∈ (omega : V)) (hp : p ∈ states k)
    (hi : i ∈ (omega : V)) :
    opair k p ∈ binary P (succ i) ↔
    (k ∈ (evs : V) ∧ ∃ a, a ∈ power (omega : V) ∧ opair (succ k) (push p a) ∈ binary P i) ∨
    (k ∉ (evs : V) ∧ ∀ a, a ∈ power (omega : V) → opair (succ k) (push p a) ∈ binary P i) := by
  rw [binary,natRec_succ (H := move) (by unfold move; prove_def) hi,move,mem_sep,
    and_iff_right (pos_mem hk hp),pfst_opair,psnd_opair]
  rfl

theorem parity_flip {k : V} (hk : k ∈ (omega : V)) : succ k ∈ (evs : V) ↔ k ∉ (evs : V) := by
  obtain ⟨n,hn,e | e⟩ := dbl_cases hk
  · rw [e]
    exact iff_of_false (succ_dbl_notMem_evs hn) (fun h => h (dbl_mem_evs hn))
  · rw [e,← dbl_succ hn]
    exact iff_of_true (dbl_mem_evs (succ_mem_omega hn)) (succ_dbl_notMem_evs hn)

/-- i counts from the innermost step. k counts from the outside, so the
next tail is number k+1, existential exactly when k is even. -/
def pattern (d : V) : V :=
  sep omega fun i => ∃ k, k ∈ (evs : V) ∧ adn k (succ i) = d

theorem polarity {d i k : V} (hi : i ∈ (omega : V)) (e : adn k (succ i) = d) :
    i ∈ pattern d ↔ k ∈ (evs : V) := by
  have cancel {n : V} (hn : n ∈ (omega : V)) (l : V) : adn l n = adn k n → l = k := by
    refine omega_induction (P := fun j => adn l j = adn k j → l = k) (by prove_def) ?_ ?_ hn
    · rw [adn_empty,adn_empty]
      exact id
    intro j hj ih
    rw [adn_succ _ hj,adn_succ _ hj]
    exact fun h => ih (succ_inj h)
  rw [pattern,mem_sep,and_iff_right hi]
  constructor
  · rintro ⟨l,hl,eq⟩
    exact cancel (succ_mem_omega hi) l (eq.trans e.symm) ▸ hl
  · exact fun h => ⟨k,h,e⟩

/-- At any split k+i=d the first k tails are already on the joint real.
The remaining i quantifiers can range over binary streams instead. -/
theorem correspondence (P d : V) {i : V} (hi : i ∈ (omega : V)) :
    ∀ k, k ∈ (omega : V) → adn k i = d → ∀ r, r ∈ Rl V →
      (r ∈ levels (marks P d) (pattern d) i ↔ opair k (unpack k r) ∈ binary P i) := by
  refine omega_induction (P := fun n => ∀ k, k ∈ (omega : V) → adn k n = d →
      ∀ r, r ∈ Rl V → (r ∈ levels (marks P d) (pattern d) n ↔
        opair k (unpack k r) ∈ binary P n))
    (by unfold levels quantify; prove_def) ?_ ?_ hi
  · intro k hk e r hr
    rw [adn_empty] at e
    subst k
    rw [levels_zero,recurrence hk hr,binary_zero hk (unpack_mem hk r hr)]
  intro n hn ih k hk e r hr
  have eq : adn (succ k) n = d := by rw [succ_adn _ hn,← adn_succ _ hn,e]
  have next (y : V) (hy : y ∈ Rl V) :
      jn r y ∈ levels (marks P d) (pattern d) n ↔
      opair (succ k) (push (unpack k r) (readBits y)) ∈ binary P n := by
    rw [ih _ (succ_mem_omega hk) eq _ (jn_mem hr hy),unpack_join hr hy hk]
  rw [levels_step _ _ hn,quantify,mem_sep,and_iff_right hr,polarity hn e,
    binary_step hk (unpack_mem hk r hr) hn]
  constructor
  · rintro (⟨he,y,hy,h⟩ | ⟨he,h⟩)
    · exact .inl ⟨he,_,read_mem y,(next y hy).1 h⟩
    · refine .inr ⟨he,fun a ha => ?_⟩
      have t := (next _ (write_mem a)).1 (h _ (write_mem a))
      rwa [read_write ha] at t
  · rintro (⟨he,a,ha,h⟩ | ⟨he,h⟩)
    · refine .inl ⟨he,_,write_mem a,(next _ (write_mem a)).2 ?_⟩
      rwa [read_write ha]
    · exact .inr ⟨he,fun y hy => (next y hy).2 (h _ (read_mem y))⟩

def payoff (P d a b : V) : Prop := opair ∅ (start a b) ∈ binary P d

theorem joint_payoff {P d x y : V} (hd : d ∈ (omega : V)) (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
    jn x y ∈ levels (marks P d) (pattern d) d ↔ payoff P d (readBits x) (readBits y) := by
  rw [correspondence P d hd _ empty_mem_omega (empty_adn hd) _ (jn_mem hx hy),
    unpack_zero (jn_mem hx hy),evn_jn hx hy,odd_jn hx hy,payoff]

end
end ReplaySteel.Internal
