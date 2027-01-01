module
public import Replay.UniformTail
public import Replay.UniformEncode
public import Replay.EncodeGame
public import Replay.Verifier

@[expose] public section

/-! A single numerical relation with the same standard horizons as
diagonal registration. The challenger can ask for any depth up to the
budget before the game begins. At standard horizons the maximal depth
already suffices by padding. In arbitrary hosts we retain this choice
explicitly. -/
set_option autoImplicit false
namespace Replay.Host.Uniform

theorem of_valid {U : Spec ℕ} (e : Exact U) {K V : ℕ}
    (hv : (Format.mk (B := standardBinary) U.N U.cap U.D).valid K V) :
    valid standardBinary U K V := by
  refine ⟨e.laws,hv.1,?_⟩
  intro k t b S r hm P
  obtain ⟨A,fresh,older,resume⟩ := hv.2 k t b S r hm P
  refine ⟨A,fun w => tail_of_fight e (m := U.D) (zs := []) rfl (fresh w),
    fun p a w ht => tail_of_fight e (m := U.D) (zs := []) rfl (older p a w ht),?_⟩
  intro p a w i Z hi hr hs
  obtain ⟨zs,rfl,rfl⟩ := e.read i Z hr
  apply tail_of_fight e (Nat.sub_add_cancel hi.le)
  apply resume p a w zs hi
  unfold Format.saved
  rw [Natural.standard_num]
  exact hs

variable {X : Type} [LinearOrder X] {R : Probe X} (B : Binary R)

def win (D K N : X) : Prop :=
  ∃ cap L J H V, valid B ⟨N,cap,D,L,J,H⟩ K V

def test (K N : X) : Prop := ∀ D, D ≤ K → win B D K N

def every : Prop := ∀ K, R.ops.base < K → ∃ N, K < N ∧ test B K N

def often : Prop := ∀ a, ∃ K, a < K ∧ ∃ N, K < N ∧ test B K N

variable {B} {K N : X}

theorem specialize (h : R.Laws) (d : ℕ) (hw : win B (Format.num R d) K N) :
    ∃ cap V, (Format.mk (B := B) N cap d).valid K V := by
  obtain ⟨cap,L,J,H,V,hv⟩ := hw
  exact ⟨cap,V,to_valid h rfl hv⟩

theorem at_depth (h : R.Laws) (d : ℕ) (hd : h.fuel.numeral d ≤ K) (ht : test B K N) :
    ∃ cap V, (Format.mk (B := B) N cap d).valid K V :=
  specialize h d (ht _ (by rw [num_eq h]; exact hd))

theorem win_iff {d k n : ℕ} (hk : k ≤ n) :
    win standardBinary d k n ↔ q d k n := by
  rw [← certificate_iff hk]
  constructor
  · intro hw
    exact specialize standardLaws d (by rwa [Natural.standard_num])
  rintro ⟨cap,V,hv⟩
  obtain ⟨L,J,H,e⟩ := encode n cap d
  exact ⟨cap,L,J,H,V,of_valid e hv⟩

theorem test_iff {k n : ℕ} (hk : k ≤ n) :
    test standardBinary k n ↔ q k k n :=
  ⟨fun ht => (win_iff hk).mp (ht k le_rfl),
   fun h _ hd => (win_iff hk).mpr (q_weaken hd le_rfl h)⟩

theorem test_verifier {k n : ℕ} (hk : k ≤ n) :
    test standardBinary k n ↔ Verifier.qTest k k n = true :=
  (test_iff hk).trans (Verifier.qTest_iff _ _ _).symm

theorem every_iff : every standardBinary ↔ RW := by
  rw [replay_equiv]
  constructor
  · intro h k hk
    obtain ⟨n,hn,ht⟩ := h k hk
    exact ⟨n,hn,(test_iff hn.le).mp ht⟩
  intro h k hk
  obtain ⟨n,hn,ht⟩ := h k hk
  exact ⟨n,hn,(test_iff hn.le).mpr ht⟩

theorem often_iff : often standardBinary ↔ RW := by
  constructor
  · intro h
    apply replay_equiv.mpr
    intro k _
    obtain ⟨K,hk,N,hn,ht⟩ := h k
    exact ⟨N,hk.trans hn,q_weaken hk.le hk.le ((test_iff hn.le).mp ht)⟩
  intro h a
  exact ⟨a+1,Nat.lt_succ_self _,every_iff.mpr h _ (Nat.zero_lt_succ a)⟩

end Replay.Host.Uniform
