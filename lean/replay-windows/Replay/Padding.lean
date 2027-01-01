module
public import Replay.Clock

@[expose] public section

/-! Padding and shortening, including replay of a partially played tail. -/
set_option autoImplicit false
namespace Replay
variable {d D n : ℕ} {W : Type}

def pad (hd : d ≤ D) (P : Table d n) : Table D n :=
  fun j x y zs => P j x y (fun i => zs (Fin.castLE hd i))

def padBoard (hd : d ≤ D) (F : Board d n) : Board D n :=
  fun j s x y zs => F j s x y (fun i => zs (Fin.castLE hd i))

theorem pad_output (hd : d ≤ D) (P : Table d n) (x y : Word n)
    (zs : List (Word n)) (hl : zs.length = d) (us : List (Word n)) :
    output P x y zs = output (pad hd P) x y (zs ++ us) := by
  funext j
  unfold output pad
  apply congrArg (P j _ _)
  funext i
  simp only [Fin.val_castLE,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show i.val < zs.length by rw [hl]; exact i.isLt)]

structure Sim (J H : Job W) : Prop where
  side : J.side = H.side
  turn : J.turn = H.turn
  left : J.left ≤ H.left
  out : ∀ zs, zs.length = J.left → ∀ us, J.out zs = H.out (zs ++ us)

def Subbook (B C : List (Ticket W)) : Prop :=
  ∀ f ∈ B, ∃ g ∈ C, ∀ w, Sim (f w) (g w)

def Subsave (S T : List (Job W)) : Prop :=
  ∀ J ∈ S, ∃ H ∈ T, Sim J H

theorem Sim.next {J H : Job W} (h : Sim J H) (hl : 0 < J.left) (z : W) :
    Sim (J.next z) (H.next z) := by
  refine ⟨h.side,congrArg Bool.not h.turn,Nat.sub_le_sub_right h.left _,?_⟩
  intro zs hz us
  change zs.length = J.left-1 at hz
  exact h.out (z :: zs) (by simp; omega) us

theorem register_pad (hd : d ≤ D) (P : Table d n) (p : Policy n) (w : Word n) :
    Sim (register P p w) (register (pad hd P) p w) := by
  refine ⟨rfl,rfl,hd,?_⟩
  intro zs hl us
  change zs.length = d at hl
  simp only [register]
  split <;> exact pad_output hd _ _ _ _ hl _

theorem Subbook.add {B C : List (Ticket (Word n))} (hb : Subbook B C)
    (hd : d ≤ D) (P : Table d n) (p : Policy n) :
    Subbook (register P p :: B) (register (pad hd P) p :: C) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl|h
  · exact ⟨_,List.mem_cons_self,register_pad hd P p⟩
  · obtain ⟨g,hg,hs⟩ := hb f h
    exact ⟨_,List.mem_cons_of_mem _ hg,hs⟩

theorem tail_sim [Nonempty W] {J H : Job W} {S T : List (Job W)} {K L : Post W}
    (hpost : ∀ r S' T', Subsave S' T' → L r T' → K r S')
    (hj : Sim J H) (hs : Subsave S T) (ht : Tail H.left H T L) :
    Tail J.left J S K := by
  generalize he : J.left = k
  induction k generalizing J H S T with
  | zero =>
    obtain ⟨us,T',hT,hk⟩ := ht.finish
    rw [Tail]
    apply hpost _ _ T'
    · intro I hi
      obtain ⟨I',hi',h⟩ := hs I hi
      exact ⟨_,hT hi',h⟩
    · unfold Job.row
      rw [hj.side,hj.out [] he.symm us]
      exact hk
  | succ k ih =>
    obtain ⟨l,hl⟩ : ∃ l, H.left = l+1 := ⟨H.left-1,by have := hj.left; omega⟩
    have hs' : Subsave (J :: S) (H :: T) := by
      intro I hi
      rcases List.mem_cons.mp hi with rfl|hh
      · exact ⟨_,List.mem_cons_self,hj⟩
      · obtain ⟨I',hi',h⟩ := hs I hh
        exact ⟨_,List.mem_cons_of_mem _ hi',h⟩
    have step (z : W) (hz : Tail l (H.next z) (H :: T) L) :
        Tail k (J.next z) (J :: S) K := by
      apply ih (hj.next (by omega) z) hs'
      · simpa [Job.next,hl] using hz
      · simp [Job.next,he]
    rw [hl,Tail] at ht
    rw [Tail,hj.turn,hj.side]
    split at ht <;> rename_i e
    · obtain ⟨z,hz⟩ := ht
      rw [ite_eq_left e]
      exact ⟨z,step z hz⟩
    · rw [ite_eq_right e]
      exact fun z => step z (ht z)

theorem play_sim [Nonempty W] {B C : List (Ticket W)} {S T : List (Job W)} {K L : Post W}
    (hb : Subbook B C) (hs : Subsave S T) (hp : Play C T L)
    (hpost : ∀ r S' T', Subsave S' T' → L r T' → K r S') : Play B S K := by
  constructor
  · intro f hf w
    obtain ⟨g,hg,h⟩ := hb f hf
    exact tail_sim hpost (h w) hs (hp.1 g hg w)
  · intro J hJ
    obtain ⟨H,hH,h⟩ := hs J hJ
    exact tail_sim hpost h hs (hp.2 H hH)

theorem first_check {a b c : ℕ} {R : List (Row (Word n))} (ha : a ≤ b)
    (he : a = b ∨ R = []) (hc : Check R b c) : Check R a c := by
  rcases he with rfl|rfl
  · exact hc
  · exact ⟨lt_of_le_of_lt ha hc.1,hc.2.1,by simp⟩

theorem win_sim {k l a b : ℕ} {B C S T R} (hd : d ≤ D) (hk : k ≤ l)
    (ha : a ≤ b) (he : a = b ∨ R = [])
    (hb : Subbook B C) (hs : Subsave S T) (hw : Win D (n := n) l b C T R) :
    Win d k a B S R := by
  induction k generalizing l a b B C S T R with
  | zero => trivial
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [Win] at hw ⊢
      intro P
      obtain ⟨p,hp⟩ := hw (pad hd P)
      refine ⟨p,play_sim (hb.add hd P p) hs hp ?_⟩
      rintro r S' T' hs' ⟨c,hc,hk'⟩
      exact ⟨c,first_check ha he hc,ih (by omega) le_rfl (.inl rfl) (hb.add hd P p) hs' hk'⟩

theorem feedback_sim {k l a b : ℕ} {B C S T R} {F : Board d n}
    (hd : d ≤ D) (hk : k ≤ l) (ha : a ≤ b) (he : a = b ∨ R = [])
    (hb : Subbook B C) (hs : Subsave S T) (hw : Feedback (padBoard hd F) l b C T R) :
    Feedback F k a B S R := by
  induction k generalizing l a b B C S T R with
  | zero => trivial
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [Feedback] at hw ⊢
      apply play_sim hb hs hw
      rintro r S' T' hs' ⟨p,c,hc,hk'⟩
      exact ⟨p,c,first_check ha he hc,ih (by omega) le_rfl (.inl rfl)
        (hb.add hd (sectionAt F r.word) p) hs' hk'⟩

theorem q_weaken {k l : ℕ} (hd : d ≤ D) (hk : k ≤ l) (h : q D l n) : q d k n :=
  win_sim hd hk hk (.inr rfl) (by simp [Subbook]) (by simp [Subsave]) h

theorem rw_weaken {k l : ℕ} (hd : d ≤ D) (hk : k ≤ l) (h : RWin D l n) :
    RWin d k n := by
  intro F
  obtain ⟨p,hp⟩ := h (padBoard hd F)
  have hb : Subbook ([] : List (Ticket (Word n))) [] := by simp [Subbook]
  exact ⟨p,feedback_sim hd hk hk (.inr rfl) (hb.add hd (sectionAt F (zero n)) p)
    (by simp [Subsave]) hp⟩

theorem diagonal_Q : Q ↔ ∀ d, Qd d := by
  refine ⟨?_,fun h k => h k k⟩
  intro h d k hk
  obtain ⟨n,hn,hw⟩ := h (max d k) (by omega)
  exact ⟨n,by omega,q_weaken (le_max_left _ _) (le_max_right _ _) hw⟩

theorem diagonal_RW : RW ↔ ∀ d, RWd d := by
  refine ⟨?_,fun h k => h k k⟩
  intro h d k hk
  obtain ⟨n,hn,hw⟩ := h (max d k) (by omega)
  exact ⟨n,by omega,rw_weaken (le_max_left _ _) (le_max_right _ _) hw⟩

end Replay
