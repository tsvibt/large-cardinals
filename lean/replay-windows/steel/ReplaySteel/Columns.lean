module
public import SetModel.Determinacy.RealCodes

@[expose] public section

/-! Binary columns and nested joins at internal depths. A state is a function
of j, giving the left-associated tuple of j+1-bit words. Each word is the
set of its true positions. The table is the set of positive (j, tuple) pairs. -/

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal
noncomputable section
open Classical
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {m : ℕ}

def readBits (x : V) : V := sep omega fun j => app x j = succ ∅

@[defn] theorem dtRead {x : (Fin m → V) → V} (h : DT x) :
    DT fun c => readBits (x c) := by unfold readBits; prove_def

theorem read_mem (x : V) : readBits x ∈ power (omega : V) :=
  mem_power.2 fun _ h => by rw [readBits,mem_sep] at h; exact h.1

def writeBits (a : V) : V := lam omega fun j => if j ∈ a then succ ∅ else ∅

theorem digit {a j : V} (hj : j ∈ (omega : V)) :
    app (writeBits a) j = if j ∈ a then succ ∅ else ∅ :=
  app_lam (F := fun j => if j ∈ a then succ ∅ else ∅) hj

theorem write_mem (a : V) : writeBits a ∈ Rl V := by
  unfold writeBits
  apply mem_Rl.2
  apply (isFn_lam _).isFunc
  intro j hj
  rw [app_lam hj]
  split
  · exact succ_mem_omega empty_mem_omega
  · exact empty_mem_omega

theorem read_write {a : V} (ha : a ∈ power (omega : V)) : readBits (writeBits a) = a := by
  apply SetModel.ext
  intro j
  rw [readBits,mem_sep]
  constructor
  · rintro ⟨hj,e⟩
    by_contra h
    rw [digit hj,ite_eq_right h] at e
    exact succ_ne_empty _ e.symm
  · intro h
    have hj := mem_power.1 ha j h
    exact ⟨hj,by rw [digit hj,ite_eq_left h]⟩

def cut (a n : V) : V := sep n fun j => j ∈ a

@[defn] theorem dtCut {a n : (Fin m → V) → V} (ha : DT a) (hn : DT n) :
    DT fun c => cut (a c) (n c) := by unfold cut; prove_def

theorem cut_iff {a b n : V} : cut a n = cut b n ↔ ∀ j, j ∈ n → (j ∈ a ↔ j ∈ b) := by
  constructor
  · intro e j hj
    have t : j ∈ cut a n ↔ j ∈ cut b n := by rw [e]
    rwa [cut,cut,mem_sep,mem_sep,and_iff_right hj,and_iff_right hj] at t
  · intro h
    apply SetModel.ext
    intro j
    rw [cut,cut,mem_sep,mem_sep]
    exact and_congr_right (h j)

theorem write_rst {a b n : V} (hn : n ∈ (omega : V)) (h : cut a n = cut b n) :
    rst (writeBits a) n = rst (writeBits b) n := by
  have sub := mem_omega_subset hn
  have f := mem_Rl.1 (write_mem a)
  have g := mem_Rl.1 (write_mem b)
  apply (f.rst sub).ext (g.rst sub)
  intro j hj
  rw [f.app_rst sub hj,g.app_rst sub hj,digit (sub j hj),digit (sub j hj)]
  simp only [cut_iff.1 h j hj]

def start (a b : V) : V :=
  lam omega fun j => opair (cut a (succ j)) (cut b (succ j))

def push (p a : V) : V :=
  lam omega fun j => opair (app p j) (cut a (succ j))

@[defn] theorem dtStart {a b : (Fin m → V) → V} (ha : DT a) (hb : DT b) :
    DT fun c => start (a c) (b c) := by unfold start; prove_def

@[defn] theorem dtPush {p a : (Fin m → V) → V} (hp : DT p) (ha : DT a) :
    DT fun c => push (p c) (a c) := by unfold push; prove_def

def more (_ f : V) : V :=
  lam (Rl V) fun r => push (app f (evn r)) (readBits (odd r))

def unpack (d r : V) : V :=
  app (natRec (lam (Rl V) fun x => start (readBits (evn x)) (readBits (odd x))) more d) r

@[defn] theorem dtUnpack {d r : (Fin m → V) → V} (hd : DT d) (hr : DT r) :
    DT fun c => unpack (d c) (r c) := by unfold unpack more; prove_def

theorem unpack_zero {r : V} (hr : r ∈ Rl V) :
    unpack ∅ r = start (readBits (evn r)) (readBits (odd r)) := by
  rw [unpack,natRec_empty (H := more) (by unfold more; prove_def),app_lam hr]

theorem unpack_step {r d : V} (hr : r ∈ Rl V) (hd : d ∈ (omega : V)) :
    unpack (succ d) r = push (unpack d (evn r)) (readBits (odd r)) := by
  rw [unpack,natRec_succ (H := more) (by unfold more; prove_def) hd]
  unfold more
  rw [app_lam hr]
  rfl

theorem unpack_join {r z d : V} (hr : r ∈ Rl V) (hz : z ∈ Rl V) (hd : d ∈ (omega : V)) :
    unpack (succ d) (jn r z) = push (unpack d r) (readBits z) := by
  rw [unpack_step (jn_mem hr hz) hd,evn_jn hr hz,odd_jn hr hz]

/-- 2^(d+1) times the number of bits requested per column. -/
def span (d n : V) : V := natRec (dbl n) (fun _ r => dbl r) d

@[defn] theorem dtSpan {d n : (Fin m → V) → V} (hd : DT d) (hn : DT n) :
    DT fun c => span (d c) (n c) := by unfold span; prove_def

theorem span_zero (n : V) : span ∅ n = dbl n := natRec_empty (by prove_def)

theorem span_step {d : V} (hd : d ∈ (omega : V)) (n : V) :
    span (succ d) n = dbl (span d n) :=
  natRec_succ (H := fun _ r => dbl r) (by prove_def) hd

theorem span_spec {d n : V} (hd : d ∈ (omega : V)) (hn : n ∈ (omega : V)) :
    span d n ∈ (omega : V) ∧ n ⊆ span d n := by
  refine omega_induction (P := fun k => span k n ∈ (omega : V) ∧ n ⊆ span k n)
    (by prove_def) ?_ ?_ hd
  · rw [span_zero]
    exact ⟨dbl_mem hn,subset_dbl hn⟩
  intro k hk ih
  rw [span_step hk]
  exact ⟨dbl_mem ih.1,fun i hi => subset_dbl ih.1 i (ih.2 i hi)⟩

theorem span_lt {d n k : V} (hd : d ∈ (omega : V)) (hn : n ∈ (omega : V)) (h : k ∈ n) :
    span d k ∈ span d n := by
  refine omega_induction (P := fun i => span i k ∈ span i n) (by prove_def) ?_ ?_ hd
  · rw [span_zero,span_zero]
    exact dbl_lt' hn h
  intro i hi ih
  rw [span_step hi,span_step hi]
  exact dbl_lt' (span_spec hi hn).1 ih

theorem span_inj {d n k : V} (hd : d ∈ (omega : V)) (hn : n ∈ (omega : V))
    (hk : k ∈ (omega : V)) (e : span d n = span d k) : n = k := by
  revert e
  refine omega_induction (P := fun i => span i n = span i k → n = k) (by prove_def) ?_ ?_ hd
  · rw [span_zero,span_zero]
    exact dbl_inj hn hk
  intro i hi ih
  rw [span_step hi,span_step hi]
  exact fun h => ih (dbl_inj (span_spec hi hn).1 (span_spec hi hk).1 h)

private theorem halves {x y n : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hn : n ∈ (omega : V))
    (e : rst x (dbl n) = rst y (dbl n)) :
    rst (evn x) n = rst (evn y) n ∧ rst (odd x) n = rst (odd y) n := by
  have sub := mem_omega_subset (dbl_mem hn)
  have same (j : V) (hj : j ∈ dbl n) : app x j = app y j := by
    rw [← (mem_Rl.1 hx).app_rst sub hj,e,(mem_Rl.1 hy).app_rst sub hj]
  have s := mem_omega_subset hn
  constructor
  · have f := mem_Rl.1 (evn_mem hx)
    have g := mem_Rl.1 (evn_mem hy)
    apply (f.rst s).ext (g.rst s)
    intro j hj
    rw [f.app_rst s hj,g.app_rst s hj,app_evn (s j hj),app_evn (s j hj),same _ (dbl_lt' hn hj)]
  · have f := mem_Rl.1 (odd_mem hx)
    have g := mem_Rl.1 (odd_mem hy)
    apply (f.rst s).ext (g.rst s)
    intro j hj
    rw [f.app_rst s hj,g.app_rst s hj,app_odd (s j hj),app_odd (s j hj),same _ (dbl_lt hn j hj)]

private theorem read_cut {x y n k : V} (hx : x ∈ Rl V) (hy : y ∈ Rl V) (hn : n ∈ (omega : V))
    (e : rst x n = rst y n) (h : k ⊆ n) :
    cut (readBits x) k = cut (readBits y) k := by
  apply cut_iff.2
  intro j hj
  have s := mem_omega_subset hn
  rw [readBits,readBits,mem_sep,mem_sep,← (mem_Rl.1 hx).app_rst s (h j hj),e,
    (mem_Rl.1 hy).app_rst s (h j hj)]

theorem prefix_key {d j : V} (hd : d ∈ (omega : V)) (hj : j ∈ (omega : V)) :
    ∀ x y, x ∈ Rl V → y ∈ Rl V → rst x (span d (succ j)) = rst y (span d (succ j)) →
      app (unpack d x) j = app (unpack d y) j := by
  have hn := succ_mem_omega hj
  refine omega_induction (P := fun k => ∀ x y, x ∈ Rl V → y ∈ Rl V →
    rst x (span k (succ j)) = rst y (span k (succ j)) →
      app (unpack k x) j = app (unpack k y) j) (by prove_def) ?_ ?_ hd
  · intro x y hx hy e
    rw [span_zero] at e
    obtain ⟨a,b⟩ := halves hx hy hn e
    rw [unpack_zero hx,unpack_zero hy,start,start,app_lam hj,app_lam hj,
      read_cut (evn_mem hx) (evn_mem hy) hn a (Subset.refl _),
      read_cut (odd_mem hx) (odd_mem hy) hn b (Subset.refl _)]
  intro k hk ih x y hx hy e
  rw [span_step hk] at e
  obtain ⟨hs,sub⟩ := span_spec hk hn
  obtain ⟨a,b⟩ := halves hx hy hs e
  rw [unpack_step hx hk,unpack_step hy hk,push,push,app_lam hj,app_lam hj,
    ih _ _ (evn_mem hx) (evn_mem hy) a,read_cut (odd_mem hx) (odd_mem hy) hs b sub]

/-- Output as a set of hit positions. No condition on unused table entries. -/
def output (P p : V) : V := sep omega fun j => opair j (app p j) ∈ P

@[defn] theorem dtOutput {P p : (Fin m → V) → V} (hP : DT P) (hp : DT p) :
    DT fun c => output (P c) (p c) := by unfold output; prove_def

def marks (P d : V) : V :=
  sep (FinSeq (omega : V)) fun s => ∃ x, x ∈ Rl V ∧ ∃ j, j ∈ output P (unpack d x) ∧
    rst x (span d (succ j)) = s

theorem mark_iff {P d x n : V} (hd : d ∈ (omega : V)) (hx : x ∈ Rl V)
    (hn : n ∈ (omega : V)) :
    rst x n ∈ marks P d ↔ ∃ j, j ∈ output P (unpack d x) ∧ span d (succ j) = n := by
  rw [marks,mem_sep,and_iff_right ((mem_Rl.1 hx).rst_mem_FinSeq hn)]
  constructor
  · rintro ⟨y,hy,j,hj,e⟩
    rw [output,mem_sep] at hj
    have hs := (span_spec hd (succ_mem_omega hj.1)).1
    have len := congrArg dom e
    rw [((mem_Rl.1 hy).rst (mem_omega_subset hs)).dom_eq,
      ((mem_Rl.1 hx).rst (mem_omega_subset hn)).dom_eq] at len
    subst n
    refine ⟨j,?_,rfl⟩
    rw [output,mem_sep,← prefix_key hd hj.1 y x hy hx e]
    exact hj
  · rintro ⟨j,hj,rfl⟩
    exact ⟨x,hx,j,hj,rfl⟩

theorem mark_at {P d x j : V} (hd : d ∈ (omega : V)) (hx : x ∈ Rl V)
    (hj : j ∈ (omega : V)) :
    rst x (span d (succ j)) ∈ marks P d ↔ j ∈ output P (unpack d x) := by
  rw [mark_iff hd hx (span_spec hd (succ_mem_omega hj)).1]
  constructor
  · rintro ⟨i,hi,e⟩
    have h : i ∈ (omega : V) := by rw [output,mem_sep] at hi; exact hi.1
    exact succ_inj (span_inj hd (succ_mem_omega h) (succ_mem_omega hj) e) ▸ hi
  · exact fun h => ⟨j,h,rfl⟩

end
end ReplaySteel.Internal
