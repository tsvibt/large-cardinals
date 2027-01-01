module
public import Replay.Collisions
public import Replay.EncodeBits
public import Replay.AllHosts

@[expose] public section

/-! Serialize a finite registration win as a numerical certificate.
A marked record has some winning history witnessing all its decoded
entries. It may forget occurrences. The step adds entries with the
chosen representatives and only creates aliases of the same objects. -/
set_option autoImplicit false
namespace Replay.Host.Natural

def Books (F : Format standardBinary) (b : ℕ) (L : List (Ticket (Word F.N))) : Prop :=
  b < 2^limit F ∧ ∀ p a, F.ticket b p a → register (table F.d F.N p) (policy F.N a) ∈ L

def Saves (F : Format standardBinary) (S : ℕ) (E : List (Job (Word F.N))) : Prop :=
  S < 2^limit F ∧ ∀ p a w zs, List.length zs < F.d → F.saved S p a w zs → rest F p a w zs ∈ E

def Rows (F : Format standardBinary) (r : ℕ) (H : List (Row (Word F.N))) : Prop :=
  r < 2^limit F ∧ ∀ a u, F.row r a u → ⟨standard.digit a standard.ops.base,word F.N u⟩ ∈ H

def Good (F : Format standardBinary) (K k : ℕ) (s : Record ℕ) : Prop :=
  k ≤ K ∧ s.time ≤ F.N ∧ ∃ L E H, Books F s.book L ∧ Saves F s.saves E ∧
    Rows F s.rows H ∧ Win F.d k s.time L E H

variable {F : Format standardBinary} {s : Record ℕ} {K V k b S r : ℕ}
  {L : List (Ticket (Word F.N))} {E : List (Job (Word F.N))} {H : List (Row (Word F.N))}

theorem Books.add (wide : Wide F) (hb : Books F b L) (p a : ℕ) :
    ∃ c, Format.old standard b c ∧ F.ticket c p a ∧
      Books F c (register (table F.d F.N p) (policy F.N a) :: L) := by
  obtain ⟨c,hc,old,here,h⟩ := insert_bit hb.1 (ticket_lt F p a)
  refine ⟨c,old,here,hc,fun q y hy => List.mem_cons.mpr ?_⟩
  exact (h _ hy).imp (ticket_eq wide) (hb.2 q y)

theorem Saves.add (wide : Wide F) (hs : Saves F S E) (p a w : ℕ) (zs : List ℕ)
    (hz : zs.length < F.d) :
    ∃ T, Format.old standard S T ∧ F.saved T p a w zs ∧
      Saves F T (rest F p a w zs :: E) := by
  obtain ⟨T,ht,old,here,h⟩ := insert_bit hs.1 (saved_lt F p a w zs hz)
  refine ⟨T,old,here,ht,fun q y v ys hl hy => List.mem_cons.mpr ?_⟩
  exact (h _ hy).imp (saved_eq wide) (hs.2 q y v ys hl)

theorem Rows.add (hr : Rows F r H) (a u : ℕ) :
    ∃ t, Format.old standard r t ∧ F.row t a u ∧
      Rows F t (⟨standard.digit a standard.ops.base,word F.N u⟩ :: H) := by
  obtain ⟨t,ht,old,here,h⟩ := insert_bit hr.1 (row_lt F a u)
  refine ⟨t,old,here,ht,fun y v hy => List.mem_cons.mpr ?_⟩
  exact (h _ hy).imp (row_eq F) (hr.2 y v)

/-- Add each saved prefix before making a move. At the leaf, the
inspection concerns only the rows already present at the last cut. -/
theorem fight (wide : Wide F) (mark : ∀ k s, F.marked V k s ↔ Good F K k s)
    (hk : k ≤ K) (book : Books F s.book L) (rows : Rows F s.rows H)
    (P A p a w : ℕ) {m : ℕ} {zs : List ℕ} (hz : zs.length + m = F.d)
    (saves : Saves F S E)
    (tail : Tail m (rest F p a w zs) E fun r E' =>
      ∃ t, Check H s.time t ∧
        Win F.d k t (register (table F.d F.N P) (policy F.N A) :: L) E' (r :: H)) :
    F.fight V k s P A p a w m (Format.turnAt zs.length) zs S := by
  induction m generalizing S E zs with
  | zero =>
    rw [Format.fight]
    intro v u ho
    rw [Tail,rest_output hz ho] at tail
    obtain ⟨t,check,win⟩ := tail
    obtain ⟨b,oldb,ticket,hb⟩ := book.add wide P A
    obtain ⟨r,oldr,row,hr⟩ := rows.add a u
    exact ⟨t,b,r,inspect_of_check rows.2 check,oldb,ticket,oldr,row,
      (mark _ _).mpr ⟨hk,check.2.1,_,_,_,hb,saves,hr,win⟩⟩
  | succ m ih =>
    obtain ⟨T,old,here,ht⟩ := saves.add wide p a w zs (by omega)
    rw [Format.fight]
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

theorem Good.step (wide : Wide F) (mark : ∀ k s, F.marked V k s ↔ Good F K k s)
    (hg : Good F K (k+1) s) : F.step V k s := by
  obtain ⟨hk,_,L,E,H,book,saves,rows,win⟩ := hg
  rw [Win] at win
  intro P
  obtain ⟨y,play⟩ := win (table F.d F.N P)
  obtain ⟨A,rfl⟩ := policy_onto F.N y
  have go := fight (S := s.saves) (E := E) wide mark (Nat.le_of_succ_le hk) book rows P A
  refine ⟨A,fun w => ?_,fun p a w hp => ?_,fun p a w zs hz he => ?_⟩
  · exact go P A w (zs := []) (Nat.zero_add _) saves
      (play.1 _ List.mem_cons_self (word F.N w))
  · exact go p a w (zs := []) (Nat.zero_add _) saves
      (play.1 _ (List.mem_cons_of_mem _ (book.2 p a hp)) (word F.N w))
  · exact go p a w (Nat.add_sub_of_le hz.le) saves (play.2 _ (saves.2 _ _ _ _ hz he))

theorem encode (wide : Wide F) (le : K ≤ F.N) (hq : q F.d K F.N) :
    ∃ V, F.valid K V := by
  obtain ⟨V,mark⟩ := mark_iff F K (Good F K) (by
    rintro k s ⟨hk,ht,L,E,H,b,e,r,_⟩
    exact ⟨hk,ht,b.1,e.1,r.1⟩)
  refine ⟨V,(mark _ _).mpr ?_,fun k t b S r hm => Good.step wide mark ((mark _ _).mp hm)⟩
  have h0 : standard.ops.base < 2 ^ limit F := Nat.pow_pos (by decide)
  have clear : ∀ i, standard.digit standard.ops.base i = true → False := by
    intro i he
    rw [standardBinary.zero] at he
    contradiction
  exact ⟨le_rfl,le,[],[],[],⟨h0,fun _ _ h => (clear _ h).elim⟩,
    ⟨h0,fun _ _ _ _ _ h => (clear _ h).elim⟩,⟨h0,fun _ _ h => (clear _ h).elim⟩,hq⟩

end Replay.Host.Natural

namespace Replay.Host

/-- Exact, horizon-preserving correspondence on standard inputs. -/
theorem certificate_iff {d k n : ℕ} (hle : k ≤ n) :
    (∃ cap V, (Format.mk (B := standardBinary) n cap d).valid k V) ↔ q d k n := by
  constructor
  · rintro ⟨_,_,hv⟩
    exact standard_q hv
  intro h
  exact ⟨Natural.cap d n,Natural.encode (F := ⟨n,Natural.cap d n,d⟩) le_rfl hle h⟩

theorem standard_cert_iff (d : ℕ) : standardBinary.CertQ d ↔ Qd d := by
  refine ⟨standard_Qd,fun h k hk => ?_⟩
  obtain ⟨n,hn,hw⟩ := h k hk
  obtain ⟨c,V,hv⟩ := (certificate_iff hn.le).mpr hw
  exact ⟨n,c,V,hn,hv⟩

theorem standard_replay_iff : RW ↔ ∀ d, standardBinary.CertQ d := by
  simp only [standard_cert_iff,← diagonal_Q,replay_equiv]

end Replay.Host
