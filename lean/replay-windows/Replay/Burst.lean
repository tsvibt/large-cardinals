module
public import Replay.Board

@[expose] public section

/-! Physical inspections and the feedback clock. Four rounds after issue
exclude the wrong policies, but only two have to be spent. -/
set_option autoImplicit false
namespace Replay.Universal
variable {n d k a b c : ℕ}

theorem combine_check {R : List (Row (Word n))} (h : Check R a b) (g : Check R b c) :
    Check R a c := by
  refine ⟨lt_trans h.1 g.1,g.2.1,fun r hr => ⟨?_,?_⟩⟩
  · rintro ⟨j,hj,hl,hb⟩
    rcases lt_or_ge j.val b with h'|h'
    · exact (h.2.2 r hr).mp ⟨j,hj,h',hb⟩
    · exact (g.2.2 r hr).mp ⟨j,h',hl,hb⟩
  · intro ha
    obtain ⟨j,hj,hl,hb⟩ := (h.2.2 r hr).mpr ha
    exact ⟨j,hj,lt_trans hl g.1,hb⟩

theorem shrink {R S : List (Row (Word n))} (h : Check R a b) (hs : S ⊆ R) :
    Check S a b := ⟨h.1,h.2.1,fun r hr => h.2.2 r (hs hr)⟩

structure State (n : ℕ) where
  time : ℕ
  book : List (Ticket (Word n))
  saved : List (Job (Word n))
  rows : List (Row (Word n))

def Safe (d k : ℕ) (s : State n) := Feedback (board d n) k s.time s.book s.saved s.rows

structure Link (s t : State n) : Prop where
  book : s.book ⊆ t.book
  saved : s.saved ⊆ t.saved
  rows : s.rows ⊆ t.rows
  check : Check s.rows s.time t.time

variable {s t u : State n}

theorem Link.trans (h : Link s t) (g : Link t u) : Link s u :=
  ⟨fun {_} ha => g.book (h.book ha),fun {_} ha => g.saved (h.saved ha),
    fun {_} ha => g.rows (h.rows ha),
    combine_check h.check (shrink g.check h.rows)⟩

noncomputable def cardAt (d : ℕ) (w : Word n) (p : Policy n) := register (sectionAt (board d n) w) p
def Issuer (d : ℕ) (s : State n) : Prop :=
  ∃ p, p.side = true ∧ cardAt d (zero n) p ∈ s.book

theorem Issuer.later (h : Issuer d s) (g : Link s t) : Issuer d t := by
  obtain ⟨p,hp,hf⟩ := h
  exact ⟨p,hp,g.book hf⟩

def born (f : Ticket (Word n)) (w : Word n) (zs : List (Word n)) : Row (Word n) :=
  ⟨(f w).side,(f w).out zs⟩

theorem play_fresh (h : Safe d (k+1) s) {f : Ticket (Word n)} (hf : f ∈ s.book)
    (w : Word n) :
    ∃ t zs p, Safe d k t ∧ Link s t ∧ born f w zs ∈ t.rows ∧
      cardAt d ((f w).out zs) p ∈ t.book := by
  rw [Safe,Feedback] at h
  obtain ⟨zs,S,hs,p,b,hb,hw⟩ := (h.1 f hf w).finish
  let r := born f w zs
  let t : State n := ⟨b,cardAt d r.word p :: s.book,S,r :: s.rows⟩
  exact ⟨t,zs,p,hw,⟨List.subset_cons_self _ _,hs,List.subset_cons_self _ _,hb⟩,
    List.mem_cons_self,List.mem_cons_self⟩

theorem issue_any (h : Safe d (k+1) s) (hs : Issuer d s) {w : Word n} (hw : Issue w) :
    ∃ t p, Safe d k t ∧ Link s t ∧ cardAt d w p ∈ t.book := by
  obtain ⟨p,hp,hf⟩ := hs
  obtain ⟨t,zs,q,ht,hl,_,hc⟩ := play_fresh h hf w
  have e : (cardAt d (zero n) p w).out zs = w := issue hw p hp zs
  rw [e] at hc
  exact ⟨t,q,ht,hl,hc⟩

/-- B at the seed would have to miss two consecutive inspections.
At least one odd index lies in the union. -/
theorem seed_side (h : Safe d (k+3) s) {p : Policy n}
    (hf : cardAt d (zero n) p ∈ s.book) : p.side = true := by
  obtain ⟨t,zs,_,ht,hl,hr,_⟩ := play_fresh h hf (zero n)
  obtain ⟨u,_,_,hu,hl',_,_⟩ := play_fresh ht (hl.book hf) (zero n)
  obtain ⟨v,_,_,_,hl'',_,_⟩ := play_fresh hu (hl'.book (hl.book hf)) (zero n)
  have hc := (hl'.trans hl'').check
  apply (hc.2.2 _ hr).mp
  have h1 := hl'.check.1
  have h2 := hl''.check.1
  have h3 := hc.2.1
  let j : Fin n := ⟨t.time + (1-t.time%2),by omega⟩
  have he : j.val % 2 = 1 := by dsimp [j]; omega
  have hj : t.time ≤ j.val ∧ j.val < v.time := by dsimp [j]; omega
  refine ⟨j,hj.1,hj.2,?_⟩
  simp only [born,cardAt,register]
  split <;> simp [seed,seedBit,he,show j.val ≠ 0 by omega]

theorem feedback_pairs (h : Safe d (k+4) s) {m : ℕ} (hm : m ≤ s.time)
    {p : Policy n} (hf : register (Clock.clock d n m) p ∈ s.book) :
    Clock.Paired d m p := by
  intro x y
  obtain ⟨t,xs,_,ht,hl,hx,_⟩ := play_fresh h hf x
  obtain ⟨u,ys,_,hu,hl',hy,_⟩ := play_fresh ht (hl.book hf) y
  obtain ⟨v,_,_,hv,hv',_,_⟩ := play_fresh hu (hl'.book (hl.book hf)) x
  obtain ⟨w,_,_,_,hw,_,_⟩ := play_fresh hv (hv'.book (hl'.book (hl.book hf))) y
  have hs : [born (register (Clock.clock d n m) p) x xs,
      born (register (Clock.clock d n m) p) y ys] ⊆ u.rows := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact hl'.rows hx
    · rw [List.mem_singleton.mp hr]
      exact hy
  exact ⟨xs,ys,u.time,v.time,w.time,lt_of_le_of_lt hm (hl.trans hl').check.1,
    shrink hv'.check hs,shrink hw.check (fun {_} ha => hv'.rows (hs ha))⟩

theorem jump (h : Safe d (k+5) s) (hs : Issuer d s) (ht : 4 ≤ s.time) :
    ∃ u, Safe d (k+2) u ∧ Link s u ∧ 2^s.time-1 ≤ u.time := by
  let m := s.time + s.time%2
  have hm : 4 ≤ m := by unfold m; omega
  have he : m % 2 = 0 := by unfold m; omega
  obtain ⟨t,p,hw,hl,hf⟩ := issue_any h hs (issue_mark n m)
  unfold cardAt at hf
  rw [clock_section hm he] at hf
  have hmt : m ≤ t.time := by have := hl.check.1; unfold m; omega
  have pair := feedback_pairs hw hmt hf
  obtain ⟨u,xs,_,hu,hlu,hr,_⟩ := play_fresh hw hf (Clock.digits n (2^m-1))
  obtain ⟨v,_,_,hv,hlv,_,_⟩ := play_fresh hu (hlu.book hf) (zero n)
  have hh := Clock.reach_of_pairs (R := u.rows) pair xs (lt_of_le_of_lt hmt hlu.check.1)
    (shrink hlv.check (by
      intro r hr'
      rcases List.mem_cons.mp hr' with rfl|hr'
      · exact hr
      · exact hr'))
  exact ⟨v,hv,(hl.trans hlu).trans hlv,le_trans (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)) 1) hh⟩

theorem cover (h : Safe d (k+8) s) (hs : Issuer d s)
    (ht : 8 ≤ s.time) (hd : d ≤ s.time) :
    ∃ u, Safe d (k+2) u ∧ Link s u ∧ cap d s.time ≤ u.time := by
  obtain ⟨t,hw,hl,hg⟩ := jump h hs (by omega)
  obtain ⟨u,hu,hl',hg'⟩ := jump hw (hs.later hl) (by have := hl.check.1; omega)
  exact ⟨u,hu,hl.trans hl',le_trans (cap_bound ht hd)
    (le_trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hg) 1) hg')⟩

end Replay.Universal
