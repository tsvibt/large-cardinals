module
public import Replay.Fair
public import Replay.Clock

@[expose] public section

/-! Realize the lower transfer's local extension property in the finite
game, with an explicit cost. The finite budget decreases at each step. -/
set_option autoImplicit false
namespace Replay.Lower

variable {d n m k : ℕ} {B : List (Ticket (Word n))} {S : List (Job (Word n))}
  {R : List (Row (Word n))}

def readBit (w : Word n) (i : ℕ) := if h : i < n then w ⟨i,h⟩ else false

def view (m : ℕ) (B : List (Ticket (Word n))) (S : List (Job (Word n)))
    (R : List (Row (Word n))) : View ℕ (Word n) where
  cut := m
  front J := J ∈ S ∨ (∃ f ∈ B, ∃ w, f w = J) ∨ (J.left = 0 ∧ J.row ∈ R)
  marked r := r ∈ R

def Budget (d k : ℕ) (s : View ℕ (Word n)) : Prop :=
  ∃ m B S R, s = view m B S R ∧ Win d k m B S R

theorem advance_of_check {b : ℕ} {B' S'} {r : Row (Word n)}
    (hc : Check R m b) (hb : B ⊆ B') (hs : S ⊆ S') :
    Advance readBit (view m B S R) (view b B' S' (r :: R)) := by
  refine ⟨hc.1,?_,fun v hv => List.mem_cons_of_mem _ hv,?_⟩
  · rintro J (h|⟨f,hf,w,h⟩|⟨hl,hr⟩)
    · exact Or.inl (hs h)
    · exact Or.inr (.inl ⟨f,hb hf,w,h⟩)
    · exact Or.inr (.inr ⟨hl,List.mem_cons_of_mem _ hr⟩)
  · intro v hv
    rw [← hc.2.2 v hv]
    constructor
    · rintro ⟨j,hm,hb,h⟩
      have hj := Nat.lt_of_lt_of_le hb hc.2.1
      exact ⟨⟨j,hj⟩,hm,hb,by simpa [readBit,hj] using h⟩
    · rintro ⟨j,hj,hb,h⟩
      exact ⟨j.val,hj,hb,by simp [readBit,j.isLt,h]⟩

/-- The next residual job really is available after the play, even if it
is already a leaf. We do not assume closure under arbitrary continuations. -/
theorem expose {J : Job (Word n)} {K : Post (Word n)}
    (h : Tail J.left J S K) :
    ∃ r S', S ⊆ S' ∧ K r S' ∧ (J ∈ S' ∨ (J.left = 0 ∧ J.row = r)) := by
  cases he : J.left with
  | zero =>
    rw [he,Tail] at h
    exact ⟨_,S,List.Subset.refl _,h,Or.inr ⟨rfl,rfl⟩⟩
  | succ l =>
    rw [he,Tail] at h
    have h' : ∃ z, Tail l (J.next z) (J :: S) K := by
      split at h
      · exact h
      · exact ⟨zero _,h _⟩
    obtain ⟨z,hz⟩ := h'
    obtain ⟨zs,S',hs,hk⟩ := hz.finish
    exact ⟨_,S',fun {_} hx => hs (List.mem_cons_of_mem J hx),hk,Or.inl (hs List.mem_cons_self)⟩

theorem handle {J : Job (Word n)} (z : Word n)
    (ht : Tail J.left J S (After d k m B R)) :
    ∃ b S' r, S ⊆ S' ∧ Check R m b ∧ Win d k b B S' (r :: R) ∧
      Respond J z (view b B S' (r :: R)) := by
  unfold Respond
  cases he : J.left with
  | zero =>
    rw [he,Tail] at ht
    obtain ⟨b,hb,hw⟩ := ht
    exact ⟨b,S,_,List.Subset.refl _,hb,hw,by simp [view]⟩
  | succ l =>
    rw [he,Tail] at ht
    have sub (w : Word n) (hw : Tail l (J.next w) (J :: S) (After d k m B R)) :
        ∃ b S' r, S ⊆ S' ∧ Check R m b ∧ Win d k b B S' (r :: R) ∧
          (view b B S' (r :: R)).front (J.next w) := by
      have eq : (J.next w).left = l := by simp [Job.next,he]
      rw [← eq] at hw
      obtain ⟨r,S',hs,⟨b,hb,hk⟩,h⟩ := expose hw
      refine ⟨b,S',r,fun {_} hx => hs (List.mem_cons_of_mem J hx),hb,hk,?_⟩
      rcases h with h|⟨h,rfl⟩
      · exact Or.inl h
      · exact Or.inr (.inr ⟨h,List.mem_cons_self⟩)
    simp only [Nat.succ_ne_zero,↓reduceIte]
    split at ht <;> rename_i h
    · obtain ⟨w,hw⟩ := ht
      obtain ⟨b,S',r,hs,hb,hk,hf⟩ := sub w hw
      exact ⟨b,S',r,hs,hb,hk,by rw [ite_eq_left h]; exact ⟨w,hf⟩⟩
    · obtain ⟨b,S',r,hs,hb,hk,hf⟩ := sub z (ht z)
      exact ⟨b,S',r,hs,hb,hk,by rw [ite_eq_right h]; exact hf⟩

abbrev Ask (d n : ℕ) := Request (Table d n) (Policy n) (Word n)

theorem service (h : Win d (k+1) m B S R) (q : Ask d n) :
    ∃ t, Budget d k t ∧ Advance readBit (view m B S R) t ∧
      Serve register (view m B S R) q t := by
  rw [Win] at h
  rcases q with P|⟨a,z⟩
  · obtain ⟨p,hp⟩ := h P
    obtain ⟨_,S',hs,b,hb,hw⟩ := (hp.1 _ List.mem_cons_self (zero n)).finish
    exact ⟨_,⟨b,_,S',_,rfl,hw⟩,advance_of_check hb (List.subset_cons_self _ _) hs,
      p,fun w => Or.inr (.inl ⟨_,List.mem_cons_self,w,rfl⟩)⟩
  · obtain ⟨p,hp⟩ := h (blank d n)
    let f := register (blank d n) p
    let J := resume register a
    by_cases hj : Tail J.left J S (After d k m (f :: B) R)
    · obtain ⟨b,S',r,hs,hb,hw,hr⟩ := handle z hj
      exact ⟨_,⟨b,_,_,_,rfl,hw⟩,advance_of_check hb (List.subset_cons_self _ _) hs,
        fun _ => hr⟩
    · obtain ⟨_,S',hs,b,hb,hw⟩ := (hp.1 _ List.mem_cons_self (zero n)).finish
      refine ⟨_,⟨b,_,S',_,rfl,hw⟩,advance_of_check hb (List.subset_cons_self _ _) hs,?_⟩
      intro hf
      change J ∈ S ∨ (∃ g ∈ B, ∃ w, g w = J) ∨ (J.left = 0 ∧ J.row ∈ R) at hf
      rcases hf with hS|⟨g,hg,w,he⟩|⟨he,hr⟩
      · exact (hj (hp.2 J hS)).elim
      · apply False.elim
        apply hj
        rw [← he]
        exact hp.1 g (List.mem_cons_of_mem _ hg) w
      · change Respond J z _
        rw [Respond,ite_eq_left he]
        exact List.mem_cons_of_mem _ hr

theorem clockBlock (h : Win d (k+4) m B S R) :
    ∃ t, Budget d (k+2) t ∧ Advance readBit (view m B S R) t ∧ 2^m-1 ≤ t.cut := by
  rw [Win] at h
  obtain ⟨p,hp⟩ := h (Clock.clock d n m)
  obtain ⟨xs,_,hs,a,h₁,hk⟩ :=
    (hp.1 _ List.mem_cons_self (Clock.digits n (2^m-1))).finish
  rw [Win] at hk
  obtain ⟨p',hp'⟩ := hk (blank d n)
  obtain ⟨_,_,hs',b,h₂,hw⟩ := (hp'.1 _ List.mem_cons_self (zero n)).finish
  refine ⟨_,⟨b,_,_,_,rfl,hw⟩,?_,Clock.reach (k := k) (p := p) hp xs h₁.1 h₂⟩
  exact (advance_of_check h₁ (List.subset_cons_self _ _) hs).trans
    (advance_of_check h₂ (List.subset_cons_self _ _) hs')

/-- One service followed by two clock rounds. The service already moves
m to at least m+1, so the combined jump covers 2^m without a fourth move. -/
theorem finite_extension {s : View ℕ (Word n)} (h : Budget d (k+5) s) (q : Ask d n) :
    ∃ t, Budget d (k+2) t ∧ Advance readBit s t ∧ 2^s.cut ≤ t.cut ∧ Serve register s q t := by
  obtain ⟨m,B,S,R,rfl,hw⟩ := h
  obtain ⟨u,⟨b,_,_,_,rfl,hb⟩,ha,hq⟩ := service hw q
  obtain ⟨t,ht,hu,he⟩ := clockBlock hb
  refine ⟨t,ht,ha.trans hu,?_,hq.later hu⟩
  have hm : m+1 ≤ b := ha.lt
  have hf : 2^(m+1) ≤ 2^b := Nat.pow_le_pow_right (by decide) hm
  rw [Nat.pow_succ] at hf
  have : 0 < 2^m := Nat.pow_pos (by decide)
  change 2^m ≤ t.cut
  omega

end Replay.Lower
