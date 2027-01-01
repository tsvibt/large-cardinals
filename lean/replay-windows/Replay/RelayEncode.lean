module
public import Replay.EncodeGame
public import Replay.RelayBoard

@[expose] public section

/-! Encode a finite feedback win. Every mark has a witnessing history
for one fixed board. The next table depends on the output of the current
play, so its code and the responding policy are chosen at the leaf. -/
set_option autoImplicit false
namespace Replay.Host.Relay
open Natural

def Good (F : Format standardBinary) (G K k : ℕ) (s : Record ℕ) : Prop :=
  k ≤ K ∧ s.time ≤ F.N ∧ ∃ L E H, Books F s.book L ∧ Saves F s.saves E ∧
    Rows F s.rows H ∧ Feedback (board F.d F.N G) k s.time L E H

variable {F : Format standardBinary} {s : Record ℕ} {G K V k S : ℕ}
  {L : List (Ticket (Word F.N))} {E : List (Job (Word F.N))} {H : List (Row (Word F.N))}

/-- The save list is extended before each word move. Only the old
rows are inspected at the cut, before the new row is added. -/
theorem encode_fight (wide : Wide F) (mark : ∀ k s, F.marked V k s ↔ Good F G K k s)
    (hk : k ≤ K) (book : Books F s.book L) (rows : Rows F s.rows H)
    (p a w : ℕ) {m : ℕ} {zs : List ℕ} (hz : zs.length + m = F.d)
    (saves : Saves F S E)
    (tail : Tail m (rest F p a w zs) E fun r E' =>
      ∃ y : Policy F.N, ∃ t, Check H s.time t ∧
        Feedback (board F.d F.N G) k t
          (register (sectionAt (board F.d F.N G) r.word) y :: L) E' (r :: H)) :
    fight F G V k s p a w m (Format.turnAt zs.length) zs S := by
  induction m generalizing S E zs with
  | zero =>
    rw [fight]
    intro v u ho
    rw [Tail,rest_output hz ho] at tail
    obtain ⟨y,t,check,win⟩ := tail
    obtain ⟨A,rfl⟩ := policy_onto F.N y
    obtain ⟨P,hP⟩ := section_exists F.N G u
    obtain ⟨b,oldb,ticket,hb⟩ := book.add wide P A
    obtain ⟨r,oldr,row,hr⟩ := rows.add a u
    rw [section_eq F.d hP] at hb
    exact ⟨P,A,t,b,r,hP,inspect_of_check rows.2 check,oldb,ticket,oldr,row,
      (mark _ _).mpr ⟨hk,check.2.1,_,_,_,hb,saves,hr,win⟩⟩
  | succ m ih =>
    obtain ⟨T,old,here,ht⟩ := saves.add wide p a w zs (by omega)
    rw [fight]
    refine ⟨T,old,here,?_,?_⟩
    · intro he
      rw [Tail,ite_eq_left (show (rest F p a w zs).turn = (rest F p a w zs).side
        from he.symm)] at tail
      obtain ⟨z,hz'⟩ := tail
      obtain ⟨i,rfl⟩ := word_onto F.N z
      rw [rest_next] at hz'
      refine ⟨i,?_⟩
      simpa only [List.length_append,List.length_singleton,Format.turnAt]
        using ih (by simp; omega) ht hz'
    · intro he i
      rw [Tail,ite_eq_right (show (rest F p a w zs).turn ≠ (rest F p a w zs).side
        from Ne.symm he)] at tail
      have next := tail (word F.N i)
      rw [rest_next] at next
      simpa only [List.length_append,List.length_singleton,Format.turnAt]
        using ih (by simp; omega) ht next

theorem Good.step (wide : Wide F) (mark : ∀ k s, F.marked V k s ↔ Good F G K k s)
    (hg : Good F G K (k+1) s) : step F G V k s := by
  obtain ⟨hk,_,L,E,H,book,saves,rows,win⟩ := hg
  rw [Feedback] at win
  have go := encode_fight (S := s.saves) (E := E) wide mark (Nat.le_of_succ_le hk) book rows
  refine ⟨fun p a w hp => ?_,fun p a w zs hz he => ?_⟩
  · exact go p a w (zs := []) (Nat.zero_add _) saves
      (win.1 _ (book.2 p a hp) (word F.N w))
  · exact go p a w (Nat.add_sub_of_le hz.le) saves (win.2 _ (saves.2 _ _ _ _ hz he))

/-- The opening ticket designates the section of the all-zero word. -/
theorem encode (wide : Wide F) (le : K ≤ F.N) (h : RWin F.d K F.N) (G : ℕ) :
    ∃ V, valid F G K V := by
  obtain ⟨V,mark⟩ := mark_iff F K (Good F G K) (by
    rintro k s ⟨hk,ht,L,E,H,b,e,r,_⟩
    exact ⟨hk,ht,b.1,e.1,r.1⟩)
  obtain ⟨y,win⟩ := h (board F.d F.N G)
  obtain ⟨A,rfl⟩ := policy_onto F.N y
  obtain ⟨P,hP⟩ := section_exists F.N G 0
  have h0 : standard.ops.base < 2 ^ limit F := Nat.pow_pos (by decide)
  have clear : ∀ i, standard.digit standard.ops.base i = true → False := by
    intro i he
    rw [standardBinary.zero] at he
    contradiction
  have empty : Books F standard.ops.base [] := ⟨h0,fun _ _ hb => (clear _ hb).elim⟩
  obtain ⟨b,_,ticket,hb⟩ := empty.add wide P A
  rw [section_eq F.d hP,word_zero] at hb
  refine ⟨V,⟨P,A,b,hP,ticket,(mark _ _).mpr ?_⟩,fun k t b S r hm =>
    Good.step wide mark ((mark _ _).mp hm)⟩
  exact ⟨le_rfl,le,_,[],[],hb,⟨h0,fun _ _ _ _ _ hs => (clear _ hs).elim⟩,
    ⟨h0,fun _ _ hr => (clear _ hr).elim⟩,win⟩

end Replay.Host.Relay
