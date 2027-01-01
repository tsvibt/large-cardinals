module
public import Replay.Burst
public import Replay.Induction

@[expose] public section

/-! Feedback to registration. Each virtual round uses one issue, one
physical play, then two three-round jumps. Keep two rounds in reserve. -/
set_option autoImplicit false
namespace Replay.Universal
variable {n d k : ℕ}

structure CopyRow (d : ℕ) (r v : Row (Word n)) : Prop where
  side : r.side = v.side
  enc : Enc d r.word v.word

structure CopyJob (d : ℕ) (J H : Job (Word n)) : Prop where
  side : J.side = H.side
  turn : J.turn = H.turn
  left : J.left = H.left
  out : ∀ zs, Enc d (J.out zs) (H.out zs)

def Books (d : ℕ) (B C : List (Ticket (Word n))) : Prop :=
  ∀ f ∈ B, ∃ g ∈ C, ∀ w, CopyJob d (f w) (g w)

def Saves (d : ℕ) (S T : List (Job (Word n))) : Prop :=
  ∀ J ∈ S, ∃ H ∈ T, CopyJob d J H

variable {B C C' : List (Ticket (Word n))} {S T T' : List (Job (Word n))}
    {J H : Job (Word n)}

theorem Books.grow (h : Books d B C) (g : C ⊆ C') : Books d B C' := by
  intro f hf
  obtain ⟨f',hf',hc⟩ := h f hf
  exact ⟨_,g hf',hc⟩

theorem Saves.grow (h : Saves d S T) (g : T ⊆ T') : Saves d S T' := by
  intro f hf
  obtain ⟨f',hf',hc⟩ := h f hf
  exact ⟨_,g hf',hc⟩

theorem Books.registered (h : Books d B C) (P : Table d n) (p : Policy n)
    (hp : cardAt d (program P) p ∈ C) : Books d (register P p :: B) C := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl|hh
  · refine ⟨_,hp,fun w => ⟨rfl,rfl,rfl,fun zs => ?_⟩⟩
    simp only [cardAt,register]
    split <;> exact enc P _ _ zs
  · exact h _ hh

theorem copy_tail {K L : Post (Word n)} (hj : CopyJob d J H) (hs : Saves d S T)
    (ht : Tail H.left H T L)
    (post : ∀ r v S' T', CopyRow d r v → Saves d S' T' → T ⊆ T' → L v T' → K r S') :
    Tail J.left J S K := by
  rw [← hj.left] at ht
  generalize J.left = l at ht ⊢
  induction l generalizing J H S T with
  | zero =>
    exact post J.row H.row S T ⟨hj.side,hj.out []⟩ hs (List.Subset.refl _) ht
  | succ l ih =>
    have hs' : Saves d (J :: S) (H :: T) := by
      intro I hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact ⟨_,List.mem_cons_self,hj⟩
      · exact (hs.grow (List.subset_cons_self _ _)) _ h
    have step (z : Word n) (hz : Tail l (H.next z) (H :: T) L) :
        Tail l (J.next z) (J :: S) K := by
      have hnext : CopyJob d (J.next z) (H.next z) :=
        ⟨hj.side,congrArg Bool.not hj.turn,congrArg (· - 1) hj.left,fun zs => hj.out (z :: zs)⟩
      refine ih hnext hs' ?_ hz
      exact fun r v S' T' hc hst g => post r v S' T' hc hst
        (fun {_} hx => g (List.mem_cons_of_mem H hx))
    rw [Tail,hj.turn,hj.side]
    rw [Tail] at ht
    split at ht <;> rename_i he
    · obtain ⟨z,hz⟩ := ht
      rw [ite_eq_left he]
      exact ⟨z,step z hz⟩
    · rw [ite_eq_right he]
      exact fun z => step z (ht z)

theorem copy_play {K L : Post (Word n)} (hb : Books d B C) (hs : Saves d S T)
    (hp : Play C T L)
    (post : ∀ r v S' T', CopyRow d r v → Saves d S' T' → T ⊆ T' → L v T' → K r S') :
    Play B S K := by
  constructor
  · intro f hf w
    obtain ⟨g,hg,h⟩ := hb f hf
    exact copy_tail (h w) hs (hp.1 g hg w) post
  · intro J hJ
    obtain ⟨H,hH,h⟩ := hs J hJ
    exact copy_tail h hs (hp.2 H hH) post

/-- All slots through the virtual cut a are behind the physical time.
For quiet rows also keep the unscanned part of the *next* virtual window
which already went by in physical time. -/
def Mirror (d a : ℕ) (R : List (Row (Word n))) (s : State n) : Prop :=
  ∀ r ∈ R, ∃ v ∈ s.rows, CopyRow d r v ∧ cap d a ≤ s.time ∧
    (r.side = false → ¬Hit v.word a s.time)

variable {a : ℕ} {R : List (Row (Word n))} {s t u : State n}

theorem virtual_check (hm : Mirror d a R s) (ha : a ≤ s.time) (h8 : 8 ≤ s.time)
    (l : Link s t) (g : Link t u) (hc : cap d t.time ≤ u.time) : Check R a t.time := by
  refine ⟨lt_of_le_of_lt ha l.check.1,l.check.2.1,?_⟩
  intro r hr
  obtain ⟨v,hv,hc',hcap,hquiet⟩ := hm r hr
  constructor
  · rintro ⟨i,hi,hit,hbit⟩
    have hle := le_trans (cap_mono (d := d) (show i.val+1 ≤ t.time from hit)) hc
    obtain ⟨j,hj,hij,hjc⟩ := hc'.enc.write i hbit (le_trans hle g.check.2.1)
    rcases lt_or_ge j.val s.time with h|h
    · by_contra he
      exact hquiet (Bool.eq_false_iff.mpr he) ⟨j,le_trans hi hij,h,hj⟩
    · exact hc'.side.trans (((l.trans g).check.2.2 v hv).mp
        ⟨j,h,lt_of_lt_of_le hjc hle,hj⟩)
  · intro hs
    obtain ⟨j,hj,hjt,hb⟩ := (l.check.2.2 v hv).mpr (hc'.side.symm.trans hs)
    obtain ⟨i,hi,hij,hc''⟩ := hc'.enc.read j (by omega) hb
    refine ⟨i,?_,lt_of_le_of_lt hij hjt,hi⟩
    by_contra he
    have := cap_mono (d := d) (show i.val+1 ≤ a by omega)
    omega

theorem refresh {r v : Row (Word n)} (hm : Mirror d a R s) (l : Link s t)
    (hv : v ∈ t.rows) (hcopy : CopyRow d r v) (g : Link t u)
    (hc : cap d t.time ≤ u.time) : Mirror d t.time (r :: R) u := by
  have aux (r' v' : Row (Word n)) (hv' : v' ∈ t.rows) (h : CopyRow d r' v') :
      ∃ w ∈ u.rows, CopyRow d r' w ∧ cap d t.time ≤ u.time ∧
        (r'.side = false → ¬Hit w.word t.time u.time) := by
    refine ⟨v',g.rows hv',h,hc,fun hq hh => ?_⟩
    have ht := h.side.trans ((g.check.2.2 v' hv').mp hh)
    exact absurd (hq.symm.trans ht) (by decide)
  intro r' hr
  rcases List.mem_cons.mp hr with rfl|h
  · exact aux _ _ hv hcopy
  · obtain ⟨v',hv',hc',_⟩ := hm r' h
    exact aux _ _ (l.rows hv') hc'

theorem simulate (h : Safe d (8*k+2) s) (iss : Issuer d s)
    (ha : a ≤ s.time) (h8 : 8 ≤ s.time) (hd : d ≤ s.time)
    (hb : Books d B s.book) (hs : Saves d S s.saved) (hm : Mirror d a R s) :
    Win d k a B S R := by
  induction k generalizing a B S R s with
  | zero => trivial
  | succ k ih =>
    rw [Win]
    intro P
    rw [show 8*(k+1)+2 = (8*k+8)+1+1 by omega] at h
    obtain ⟨t,p,ht,l,hp⟩ := issue_any h iss (issue_program P)
    have hb' := (hb.grow l.book).registered P p hp
    rw [Safe,Feedback] at ht
    refine ⟨p,copy_play hb' (hs.grow l.saved) ht ?_⟩
    rintro r v S' T' hcopy hst g ⟨p',b,hc,hw⟩
    let u : State n := ⟨b,cardAt d v.word p' :: t.book,T',v :: t.rows⟩
    have lu : Link t u := ⟨List.subset_cons_self _ _,g,List.subset_cons_self _ _,hc⟩
    have su := l.trans lu
    have hu8 := le_trans h8 su.check.1.le
    have hud := le_trans hd su.check.1.le
    obtain ⟨z,hz,lz,hcap⟩ := cover (s := u) (k := 8*k) hw (iss.later su) hu8 hud
    have hmir := refresh hm su (show v ∈ u.rows from List.mem_cons_self) hcopy lz hcap
    exact ⟨u.time,virtual_check hm ha h8 su lz hcap,
      ih hz (iss.later (su.trans lz)) lz.check.1.le (le_trans hu8 lz.check.1.le)
        (le_trans hud lz.check.1.le) (hb'.grow (lu.trans lz).book) (hst.grow lz.saved) hmir⟩

/-- One fixed board suffices. The round budget L includes two spare
rounds for the last clock's counterfactual continuations. The full
initial cut K survives the simulation, independently of the budget. -/
theorem win_of_board (d k n K L : ℕ) (h8 : 8 ≤ K) (hd : d ≤ K) (hl : 3 ≤ L) (hk : 8*k+2 ≤ L)
    (h : ∃ p, Feedback (board d n) L K [cardAt d (zero n) p] [] []) :
    Win d (n := n) k K [] [] [] := by
  obtain ⟨p,hp⟩ := h
  let s : State n := ⟨K,[cardAt d (zero n) p],[],[]⟩
  have seedOK : Issuer d s := by
    have h' : Safe d L s := hp
    have he : L = L-3+3 := by omega
    rw [he] at h'
    exact ⟨p,seed_side h' List.mem_cons_self,List.mem_cons_self⟩
  have safe : Safe d (8*k+2) s := by
    have hb : Subbook ([] : List (Ticket (Word n))) [] := by simp [Subbook]
    exact feedback_sim (F := board d n) le_rfl hk le_rfl (.inl rfl)
      (hb.add le_rfl (sectionAt (board d n) (zero n)) p) (by simp [Subsave,s]) hp
  exact simulate safe seedOK (show K ≤ K from le_rfl) h8 hd (by simp [Books])
    (by simp [Saves]) (by simp [Mirror])

theorem q_of_board (d k n K : ℕ) (h8 : 8 ≤ K) (hd : d ≤ K) (hk : 8*k+2 ≤ K)
    (h : ∃ p, Feedback (board d n) K K [cardAt d (zero n) p] [] []) : q d k n :=
  win_sim le_rfl le_rfl (by omega) (.inr rfl) (by simp [Subbook]) (by simp [Subsave])
    (win_of_board d k n K K h8 hd (by omega) hk h)

theorem q_of_RWin {K : ℕ} (h8 : 8 ≤ K) (hd : d ≤ K) (hk : 8*k+2 ≤ K)
    (h : RWin d K n) : q d k n :=
  q_of_board d k n K h8 hd hk (h (board d n))

end Replay.Universal

namespace Replay

theorem fixed_equiv (d : ℕ) : RWd d ↔ Qd d := by
  constructor
  · intro h k hk
    obtain ⟨n,hn,hw⟩ := h (max d (8*k+2)) (by omega)
    exact ⟨n,by omega,Universal.q_of_RWin (by omega) (by omega) (by omega) hw⟩
  · intro h k hk
    obtain ⟨n,hn,hw⟩ := h k hk
    exact ⟨n,hn,RWin_of_q hw⟩

theorem replay_equiv : RW ↔ Q := by
  rw [diagonal_RW,diagonal_Q]
  exact forall_congr' fixed_equiv

open Product.Family

theorem replay_lower (hr : RW) (d : ℕ) :
    ∃ N : ℕ → ℕ, (∀ i, i+1 < N i ∧ q d (i+1) (N i)) ∧
      ∀ extra, let G : Product.Family d := ⟨N,extra⟩
        G.enrich.Interpreted (rich G) :=
  lower (replay_equiv.mp hr) d

end Replay
