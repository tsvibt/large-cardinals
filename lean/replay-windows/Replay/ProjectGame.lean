module
public import Replay.Unfold

@[expose] public section

/-! Soundness of a numerical certificate in the standard model.
Every ordinary ticket, boundary and row in a projected history has a
witness in the numerical ledger. A move can choose any code for its
word. Distinct codes for one word need not be identified in the ledger. -/
set_option autoImplicit false
namespace Replay.Host
open Lower
namespace ProjectGame
variable {n : ℕ} {word : ℕ → Word n}

def row (word : ℕ → Word n) (r : Row ℕ) : Row (Word n) := ⟨r.side,word r.word⟩

structure Related (word : ℕ → Word n) (J : Job ℕ) (I : Job (Word n)) : Prop where
  side : J.side = I.side
  left : J.left = I.left
  turn : J.turn = I.turn
  out : ∀ zs, word (J.out zs) = I.out (zs.map word)

theorem Related.next {J : Job ℕ} {I : Job (Word n)}
    (h : Related word J I) (z : ℕ) : Related word (J.next z) (I.next (word z)) :=
  ⟨h.side,congrArg (· - 1) h.left,congrArg Bool.not h.turn,fun zs => h.out (z :: zs)⟩

theorem Related.row_eq {J : Job ℕ} {I : Job (Word n)}
    (h : Related word J I) : row word J.row = I.row := by
  unfold row Job.row
  rw [h.side,h.out]
  rfl

def Books (word : ℕ → Word n) (mem : Ticket ℕ → Prop)
    (B : List (Ticket (Word n))) : Prop :=
  ∀ g ∈ B, ∃ f, mem f ∧ ∀ w, Related word (f w) (g (word w))

def Saves (word : ℕ → Word n) (mem : Job ℕ → Prop)
    (E : List (Job (Word n))) : Prop :=
  ∀ I ∈ E, ∃ J, mem J ∧ Related word J I

def Rows (word : ℕ → Word n) (mem : Row ℕ → Prop)
    (H : List (Row (Word n))) : Prop :=
  ∀ u ∈ H, ∃ r, mem r ∧ row word r = u

theorem check {bit : ℕ → ℕ → Bool} {s : Ledger ℕ ℕ} {H : List (Row (Word n))} {b : ℕ}
    (bits : ∀ w (i : Fin n), word w i = bit w i.val)
    (rows : Rows word s.rows H) (insp : Inspect bit n s b) : Check H s.time b := by
  refine ⟨insp.1,insp.2.1,fun u hu => ?_⟩
  obtain ⟨r,hr,rfl⟩ := rows _ hu
  change Hit (word r.word) s.time b ↔ r.side = true
  rw [← insp.2.2 r hr]
  constructor
  · rintro ⟨i,ha,hb,hi⟩
    exact ⟨i.val,ha,hb,(bits _ _).symm.trans hi⟩
  · rintro ⟨i,ha,hb,hi⟩
    let j : Fin n := ⟨i,hb.trans_le insp.2.1⟩
    exact ⟨j,ha,hb,(bits _ j).trans hi⟩

/-- During a play the numerical tail collects only fresh saves.
The ordinary tail starts with the entire list accumulated so far. -/
theorem tail (onto : Function.Surjective word)
    {m : ℕ} {J : Job ℕ} {I : Job (Word n)} {S : List (Job ℕ)} {E : List (Job (Word n))}
    {C : Post ℕ} {K : Post (Word n)} {old : Job ℕ → Prop}
    (finish : ∀ r S E, Saves word (fun j => j ∈ S ∨ old j) E → C r S → K (row word r) E)
    (jobs : Related word J I) (saves : Saves word (fun j => j ∈ S ∨ old j) E)
    (good : Tail m J S C) : Tail m I E K := by
  induction m generalizing J I S E with
  | zero =>
    rw [Tail,← jobs.row_eq]
    exact finish _ _ _ saves good
  | succ m ih =>
    have nextS : Saves word (fun j => j ∈ J :: S ∨ old j) (I :: E) := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu'
      · exact ⟨J,Or.inl List.mem_cons_self,jobs⟩
      obtain ⟨v,hv,h⟩ := saves u hu'
      exact ⟨v,hv.imp_left (List.mem_cons_of_mem _),h⟩
    rw [Tail,jobs.turn,jobs.side] at good
    rw [Tail]
    split
    · rename_i e
      rw [ite_eq_left e] at good
      obtain ⟨z,hz⟩ := good
      exact ⟨word z,ih (jobs.next z) nextS hz⟩
    · rename_i e
      rw [ite_eq_right e] at good
      intro v
      obtain ⟨z,rfl⟩ := onto v
      exact ih (jobs.next z) nextS (good z)

theorem play (onto : Function.Surjective word)
    {s : Ledger ℕ ℕ} {f : Ticket ℕ} {B : List (Ticket (Word n))}
    {E : List (Job (Word n))} {K : Post (Word n)} {bit : ℕ → ℕ → Bool}
    {win : Verdict ℕ ℕ} {k : ℕ}
    (books : Books word (fun g => g = f ∨ s.book g) B)
    (saves : Saves word s.saved E)
    (acc : Accepted bit n win k s f)
    (finish : ∀ r S E', Saves word (fun j => j ∈ S ∨ s.saved j) E' →
      Continue bit n win k s f r S → K (row word r) E') : Play B E K := by
  have init : Saves word (fun j => j ∈ ([] : List (Job ℕ)) ∨ s.saved j) E := by
    simpa only [List.not_mem_nil,false_or] using saves
  constructor
  · intro g hg v
    obtain ⟨g',hg',rel⟩ := books _ hg
    obtain ⟨w,rfl⟩ := onto v
    rw [← (rel w).left]
    exact tail onto finish (rel w) init (acc.1 _ hg' w)
  · intro I hI
    obtain ⟨J,hJ,rel⟩ := saves _ hI
    rw [← rel.left]
    exact tail onto finish rel init (acc.2 _ hJ)

/-- Project a winning numerical position to any ordinary history whose
members are witnessed by that position. The horizon need not be positive. -/
theorem project {L : Launch ℕ ℕ ℕ} {bit : ℕ → ℕ → Bool} {fuel : Fuel ℕ} {d : ℕ}
    {table : ℕ → Table d n} {policy : ℕ → Policy n} {win : Verdict ℕ ℕ}
    (words : Function.Surjective word) (tables : Function.Surjective table)
    (bits : ∀ w (i : Fin n), word w i = bit w i.val)
    (launch : ∀ p a w, Related word (L p a w) (register (table p) (policy a) (word w)))
    (succ : fuel.next = Nat.succ) (step : Unfolds L bit n fuel win)
    {k : ℕ} {s : Ledger ℕ ℕ} {B : List (Ticket (Word n))}
    {E : List (Job (Word n))} {H : List (Row (Word n))}
    (books : Books word s.book B) (saves : Saves word s.saved E)
    (rows : Rows word s.rows H) (good : win k s) : Win d k s.time B E H := by
  induction k generalizing s B E H with
  | zero => trivial
  | succ k ih =>
    rw [Win]
    intro P
    obtain ⟨p,rfl⟩ := tables P
    obtain ⟨a,acc⟩ := step k s (by rw [succ]; exact good) p
    let g := register (table p) (policy a)
    have nextB : Books word (fun f => f = L p a ∨ s.book f) (g :: B) := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht'
      · exact ⟨_,Or.inl rfl,launch p a⟩
      obtain ⟨f,hf,rel⟩ := books _ ht'
      exact ⟨f,Or.inr hf,rel⟩
    refine ⟨policy a,play words nextB saves acc ?_⟩
    rintro r S E' nextS ⟨b,insp,ok⟩
    refine ⟨b,check bits rows insp,ih (s := s.push (L p a) r S b) nextB nextS ?_ ok⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu'
    · exact ⟨r,Or.inl rfl,rfl⟩
    obtain ⟨r',hr,rel⟩ := rows _ hu'
    exact ⟨r',Or.inr hr,rel⟩

end ProjectGame

/-- An unfolding on standard numbers yields a win in the original game.
Only words and tables require surjective decoding. The responder supplies
a policy by decoding the chosen numerical response. -/
theorem q_of_unfolds (L : Launch ℕ ℕ ℕ) (bit : ℕ → ℕ → Bool) (fuel : Fuel ℕ)
    (d n k : ℕ) (word : ℕ → Word n) (table : ℕ → Table d n) (policy : ℕ → Policy n)
    (words : Function.Surjective word) (tables : Function.Surjective table)
    (bits : ∀ w (i : Fin n), word w i = bit w i.val)
    (launch : ∀ p a w, (L p a w).side = (policy a).side ∧ (L p a w).left = d ∧
      (L p a w).turn = true ∧ ∀ zs, word ((L p a w).out zs) =
        (register (table p) (policy a) (word w)).out (zs.map word))
    (succ : fuel.next = Nat.succ) (win : Verdict ℕ ℕ) (step : Unfolds L bit n fuel win)
    (initial : win k (start k)) : q d k n := by
  refine ProjectGame.project (policy := policy) (s := start k) (B := []) (E := []) (H := [])
    words tables bits ?_ succ step (by simp [ProjectGame.Books]) (by simp [ProjectGame.Saves])
      (by simp [ProjectGame.Rows]) initial
  intro p a w
  obtain ⟨side,left,turn,out⟩ := launch p a w
  exact ⟨side,left,turn,out⟩

end Replay.Host
