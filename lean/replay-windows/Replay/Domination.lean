module
public import Replay.Reflection
public import Replay.Verifier

@[expose] public section

/-! Quantitative lower bound. Fix a derivation and a standard height r.
A constant number of registration rounds at a sufficiently large initial
cut K already forces bounded witnesses below the winning horizon. This
theorem does not assume the existence of arbitrarily large winning games. -/
set_option autoImplicit false
open Filter
namespace Replay

def expStack : ℕ → ℕ → ℕ
  | 0, x => x
  | r+1, x => 2 ^ expStack r x

open Product Product.Family Lower Upper Logic
noncomputable section

variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}

theorem stack_in_cut (hc : G.Cut I) (r : ℕ) (x : Subtype I) (v : ℕ → ℕ)
    (hv : ∀ᶠ i in U, coord x.val i = v i) :
    ∃ y : Subtype I, ∀ᶠ i in U, coord y.val i = expStack r (v i) := by
  induction r with
  | zero => exact ⟨x,hv⟩
  | succ r ih =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨powTime hc y,((G.exp_eq y.val).and hy).mono fun _ h =>
      h.1.trans (congrArg (2 ^ ·) h.2)⟩

theorem marked_start (d : ℕ) (N K A : ℕ → ℕ) :
    let G := (library d N K A).enrich
    ∃ s : Name, ∀ i,
      G.st s i = view (K i) [] [] [] ∧ G.left s i = i+1 ∧ G.num s i = A i := by
  refine ⟨.app 20 [],fun i => ?_⟩
  unfold st left num
  rw [preserved (k := 3)]
  exact ⟨rfl,rfl,rfl⟩

/-- A fresh root allows an arbitrary sequence of starting cuts and one
arbitrary marked input. The number of available rounds is i+1 at index i. -/
theorem marked_transfer (K A : ℕ → ℕ) (hs : ∀ i, i+1 ≤ K i)
    (hw : ∀ i, Win d (n := G.size i) (i+1) (K i) [] [] [])
    (s : Name) (hm : ∀ i, G.st s i = view (K i) [] [] [] ∧
      G.left s i = i+1 ∧ G.num s i = A i)
    (r : ℕ) (ha : ∀ i, A i ≤ expStack r (K i)) :
    ∃ I, G.Cut I ∧ DeterminedOn G.launch G.digit I ∧
      ∃ x : Subtype I, ∀ᶠ i in U, coord x.val i = A i := by
  have hb : G.Big s := by
    constructor
    · apply Eventually.of_forall
      intro i
      refine ⟨K i,[],[],[],(hm i).1,?_⟩
      rw [(hm i).2.1]
      exact hw i
    · intro k
      exact (large k).mono fun i hi => (hm i).2.1.symm ▸ Nat.le_succ_of_le hi.le
  obtain ⟨I,hi,hn,hd,hl,he,det⟩ := common_cut G.extendible
    (show G.Viable (G.lift s) from ⟨s,rfl,hb⟩) G.exp_mono G.horizon G.bounded
  have hk : ∀ᶠ i in U, coord (G.now s) i = K i :=
    (G.now_eq s).mono fun i h => h.trans (congrArg View.cut (hm i).1)
  have hle : G.start ≤ G.now s := loc_le.mpr ((G.start_eq.and hk).mono fun i h =>
    h.1.trans_le ((hs i).trans_eq h.2.symm))
  have hc : G.Cut I := ⟨hd _ _ hi hle,hn,hd,hl,he⟩
  obtain ⟨y,hy⟩ := stack_in_cut hc r ⟨G.now s,hi⟩ K hk
  have hx : ∀ᶠ i in U, coord (stamp G.num s) i = A i :=
    (coord_stamp _ s).mono fun i h => h.trans (hm i).2.2
  have hxy : stamp G.num s ≤ y.val := loc_le.mpr ((hx.and hy).mono fun i h =>
    h.1.trans_le ((ha i).trans_eq h.2.symm))
  exact ⟨I,hc,det,⟨_,hd _ _ y.property hxy⟩,hx⟩


/-- Any such sequence of winning games must yield at least one coordinate
where the marked input has a small witness. The stack may have any fixed
finite height, on both sides. -/
theorem one_witness (φ : ArForm) (hp : Two.Provable (TheoryAt d) φ.piTwo)
    (r : ℕ) (N K A : ℕ → ℕ) (hs : ∀ i, i+1 ≤ K i)
    (hw : ∀ i, Win d (n := N i) (i+1) (K i) [] [] [])
    (ha : ∀ i, A i ≤ expStack r (K i)) :
    ∃ i b, expStack r b < N i ∧ φ.sat natOps [b,A i] := by
  let G := (library d N K A).enrich
  obtain ⟨s,hm⟩ := marked_start d N K A
  obtain ⟨I,hc,det,x,hx⟩ := marked_transfer (G := G) K A hs hw s hm r ha
  have h : Arithmetic G := library_arithmetic d N K A
  have all := instances_of_tables h hc (library_tables d N K A) (library_tape d N K A)
    (actual_win h.toClosed hc det)
  have truth := hp.sound h hc (theory_on_cut h hc all) [] []
  obtain ⟨b,hb⟩ := (φ.piTwo_eval h hc).mp truth x
  obtain ⟨y,hy⟩ := stack_in_cut hc r b (coord b.val) (Eventually.of_forall fun _ => rfl)
  have ht := (bounded_agreement h hc (library_bounded d N K A) φ [b,x]).mp hb
  obtain ⟨i,hi,hx',hy',hn⟩ := (ht.and (hx.and (hy.and (inside hc y)))).exists
  refine ⟨i,coord b.val i,hy' ▸ hn,?_⟩
  rw [← hx']
  exact hi

/-- Constant round bound. In Win the initial time and number of
rounds are independent. The threshold m may depend on the proof and r,
and is independent of K and n. -/
theorem bounded_rounds (φ : ArForm) (hp : Two.Provable (TheoryAt d) φ.piTwo) (r : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ K n, m ≤ K → Win d (n := n) m K [] [] [] →
      ∀ a ≤ expStack r K, ∃ b, expStack r b < n ∧ φ.sat natOps [b,a] := by
  by_contra he
  have bad (i : ℕ) : ∃ K n a, i+1 ≤ K ∧ Win d (n := n) (i+1) K [] [] [] ∧
      a ≤ expStack r K ∧ ¬ ∃ b, expStack r b < n ∧ φ.sat natOps [b,a] := by
    by_contra hn
    apply he
    refine ⟨i+1,Nat.succ_pos _,fun K n hs hw a ha => ?_⟩
    by_contra hf
    exact hn ⟨K,n,a,hs,hw,ha,hf⟩
  obtain ⟨K,hK⟩ := Classical.skolem.mp bad
  obtain ⟨N,hN⟩ := Classical.skolem.mp hK
  obtain ⟨A,hA⟩ := Classical.skolem.mp hN
  obtain ⟨i,b,hb⟩ := one_witness φ hp r N K A (fun i => (hA i).1)
    (fun i => (hA i).2.1) (fun i => (hA i).2.2.1)
  exact (hA i).2.2.2 ⟨b,hb⟩


open Universal

/-- A single board with a fixed number of rounds, independent of the
starting time, already enforces the numerical bound. -/
theorem board_domination (φ : ArForm) (hp : Two.Provable (TheoryAt d) φ.piTwo) (r : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ K n, max d (8*m+2) ≤ K →
      (∃ p, Feedback (board d n) (8*m+2) K [cardAt d (zero n) p] [] []) →
      ∀ a ≤ expStack r K, ∃ b, expStack r b < n ∧ φ.sat natOps [b,a] := by
  obtain ⟨m,hm,h⟩ := bounded_rounds φ hp r
  exact ⟨m,hm,fun K n hK hw => h K n (by omega)
    (win_of_board d m n K _ (by omega) (by omega) (by omega) le_rfl hw)⟩

/-- Even the tail depth can be held fixed once the derivation is given.
Every higher depth works after the same round threshold. -/
theorem fixed_domination (φ : ArForm) (hp : Two.Provable (TheoryAt d) φ.piTwo) (r : ℕ) :
    ∃ M : ℕ, ∀ D K n, d ≤ D → M ≤ K → RWin D K n →
      ∀ a ≤ expStack r K, ∃ b, expStack r b < n ∧ φ.sat natOps [b,a] := by
  obtain ⟨m,hm,h⟩ := bounded_rounds φ hp r
  refine ⟨max d (8*m+2),fun D K n hd hk hw => ?_⟩
  have win := rw_weaken hd le_rfl hw (board d n)
  exact h K n (by omega) (win_of_board d m n K K (by omega) (by omega) (by omega)
    (by omega) win)

/-- No RW or determinacy hypothesis is needed here. The implication
restricts each successful horizon, whenever one exists. -/
theorem replay_domination (φ : ArForm) (hp : Two.Provable Theory φ.piTwo) (r : ℕ) :
    ∃ M : ℕ, ∀ k n, M ≤ k → RWin k k n →
      ∀ a ≤ expStack r k, ∃ b, expStack r b < n ∧ φ.sat natOps [b,a] := by
  obtain ⟨d,hd⟩ := proof_depth hp
  obtain ⟨M,hM⟩ := fixed_domination φ hd r
  exact ⟨max d M,fun k n hk hw => hM k k n (by omega) (by omega) hw⟩

/-- A graph on the standard numbers whose bounded-matrix totality sentence
has a derivation. Only correctness on true instances is used. -/
def Certified (f : ℕ → ℕ) : Prop :=
  ∃ φ : ArForm, Two.Provable Theory φ.piTwo ∧
    ∀ a b : ℕ, φ.sat natOps [b,a] → f a ≤ b

theorem dominates_certified {f : ℕ → ℕ} (hf : Certified f) :
    ∃ M : ℕ, ∀ k n, M ≤ k → RWin k k n → ∀ a ≤ k, f a < n := by
  obtain ⟨φ,hp,h⟩ := hf
  obtain ⟨M,hM⟩ := replay_domination φ hp 0
  refine ⟨M,fun k n hk hw a ha => ?_⟩
  obtain ⟨b,hb,hs⟩ := hM k n hk hw a ha
  exact lt_of_le_of_lt (h a b hs) hb


/-- The minimum is defined at every positive input under RW. -/
def leastHorizon (hr : RW) (k : ℕ) : ℕ := by
  classical
  exact if h : 0 < k then Nat.find (hr k h) else 0

theorem leastHorizon_spec (hr : RW) {k : ℕ} (hk : 0 < k) :
    (k < leastHorizon hr k ∧ RWin k k (leastHorizon hr k)) ∧
    ∀ n, k < n → RWin k k n → leastHorizon hr k ≤ n := by
  classical
  rw [leastHorizon,dite_eq_left hk]
  exact ⟨Nat.find_spec (hr k hk),fun _ h hw => Nat.find_min' (hr k hk) ⟨h,hw⟩⟩

theorem least_dominates (hr : RW) {f : ℕ → ℕ} (hf : Certified f) :
    ∃ M : ℕ, ∀ k, M ≤ k → ∀ a ≤ k, f a < leastHorizon hr k := by
  obtain ⟨M,hM⟩ := dominates_certified hf
  exact ⟨M+1,fun k hk => hM k _ (by omega) (leastHorizon_spec hr (by omega : 0 < k)).1.2⟩

/-- External non-derivability, uniform over all sound bounded certificate
formats. Soundness here only asks that a valid certificate bound *some*
winning horizon. No arithmetic representation theorem is presumed. -/
theorem no_provable_certificate_bound (hr : RW) (φ : ArForm)
    (hs : ∀ k b, 0 < k → φ.sat natOps [b,k] →
      ∃ n, k < n ∧ n ≤ b ∧ Verifier.rwTest k k n = true) :
    ¬ Two.Provable Theory φ.piTwo := by
  intro hp
  have h : Certified (leastHorizon hr) := by
    refine ⟨φ,hp,fun k b hb => ?_⟩
    by_cases hk : 0 < k
    · obtain ⟨n,hn,hle,hw⟩ := hs k b hk hb
      exact le_trans ((leastHorizon_spec hr hk).2 n hn
        ((Verifier.rwTest_iff _ _ _).mp hw)) hle
    · simp [leastHorizon,hk]
  obtain ⟨M,hM⟩ := least_dominates hr h
  exact lt_irrefl _ (hM M le_rfl M le_rfl)

end
end Replay
