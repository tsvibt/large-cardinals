module
public import ReplaySteel.TailClosure
public import Replay.RelaySentence

@[expose] public section
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
open Classical
variable {V : Type} [L.Structure V] [IsZFC V]
set_option maxHeartbeats 2000000

theorem initial_position {n d p a : NatObj V} {s σ P : V}
    (desc : Describes n.val d.val p.val a.val s σ P) (w : NatObj V) :
    Position n.val d.val p.val a.val w.val ∅ s σ P d.val
      (publicPair s (reply s σ n.val (word n.val w.val)) (word n.val w.val)) := by
  have real {x : V} (hx : x ∈ power n.val) : x ∈ power (omega : V) :=
    mem_power.2 fun _ t => mem_omega_subset n.mem _ (mem_power.1 hx _ t)
  have hw := real (word_mem n.val w.val)
  have hr := real (reply_mem s σ n.val (word n.val w.val))
  refine ⟨desc,d.mem,zero_addN d.mem,?_⟩
  unfold publicPair Visible
  split
  · exact ⟨start_mem hr hw,public_start _ _⟩
  exact ⟨start_mem hw hr,public_start _ _⟩

theorem ReadyAt.step {U : Uniform.Spec (NatObj V)} {h G M k : NatObj V}
    {rec' : Record (NatObj V)} (tab : Tables h U) (cap : U.cap = capacity U.N U.D)
    (marks : MarkTable U h G M) (ready : ReadyAt U h G (next k) rec') :
    Relay.Full.step (binary V) U G M k rec' := by
  obtain ⟨le,_,l,B,t,S,R,book,saves,rows,win⟩ := ready
  have dk : k ≤ U.D := fun _ hj => le _ (mem_succ.2 (.inl hj))
  obtain ⟨play,resume⟩ := (win_step U.N.val U.D.val (game U.D U.N G) k.val
    rec'.time.val l B t S R).1 win
  constructor
  · intro p a w hit
    obtain ⟨j,hj,s,σ,P,desc,eq⟩ := Books.lookup book cap hit
    have startWin := play j hj _ (word_mem U.N.val w.val)
    rw [eq,ticket_play (word_mem _ _)] at startWin
    exact LiveAt.tail tab marks dk book rows
      ⟨zero_le_obj _,t,S,s,σ,P,U.D.val,_,saves,initial_position desc w,
        (suffix_zero _ _ _).symm,startWin⟩
  intro p a w i Z hi _ hit
  obtain ⟨j,hj,s,σ,P,m,r,pos,eq,ez⟩ := Saves.lookup (U := U) saves cap hit
  have savedWin := resume j hj
  rw [eq] at savedWin
  exact LiveAt.tail tab marks dk book rows
    ⟨hi.le,t,S,s,σ,P,m,r,saves,pos,congrArg NatObj.val ez,savedWin⟩

theorem valid_of_board {U : Uniform.Spec (NatObj V)} {h : NatObj V}
    (tab : Tables h U) (cap : U.cap = capacity U.N U.D)
    (le : U.D ≤ U.N) (boardWin : BoardWin U.D.val U.D.val U.N.val) (G : NatObj V) :
    ∃ M, Relay.Full.valid (binary V) U G U.D M := by
  obtain ⟨M,marks⟩ := mark_table U h G
  refine ⟨M,tab.closed,?_,fun k u b A y hit =>
    ReadyAt.step tab cap marks ((marks (next k) ⟨u,b,A,y⟩).1 hit)⟩
  obtain ⟨p,s,σ,sec,legal,win,outputBits⟩ := board_opening U.D U.N G boardWin
  obtain ⟨a,pol⟩ := policy_number U.N s σ
  have desc : Describes U.N.val U.D.val p.val a.val s σ
      (sectionAt (entries U.D.val U.N.val G.val) ∅) :=
    describes_iff.2 ⟨legal,pol,outputBits⟩
  obtain ⟨b,_,hit,book⟩ := Books.insert (n := U.N) (d := U.D) (c := U.cap)
    (b := zero) (books_empty _ _ _) desc
  refine ⟨p,a,b,sec,hit,(marks _ _).2 ?_⟩
  exact ⟨fun _ e => e,le,∅,_,∅,∅,∅,book,saves_empty _ _ _ _,log_empty _,win⟩

/-- The same argument includes zero budget. Only the horizon must be positive. -/
theorem full_of_board (k n : NatObj V) (lt : k < n) (win : BoardWin k.val k.val n.val) :
    Relay.Full.win (binary V) k k n := by
  obtain ⟨h,L,J,H,_,tables'⟩ := uniform_tables n k (lt_of_le_of_lt (zero_le_obj k) lt)
  exact fun G => ⟨capacity n k,L,J,H,valid_of_board (tables' _).1 rfl lt.le win G⟩

theorem full_book_horizons {f : V} (hf : WoodinSequence f) (k : NatObj V) (hk : zero < k) :
    ∃ n : NatObj V, k < n ∧ Relay.Full.win (binary V) k k n ∧
      ∃ h L J H, Tables h ⟨n,capacity n k,k,L,J,H⟩ ∧
        Uniform.closed (binary V) ⟨n,capacity n k,k,L,J,H⟩ ∧ ∀ G, BookOpening k n G := by
  obtain ⟨x,hx,lt,boardWin⟩ := board_horizons hf k.mem k.mem
  let n : NatObj V := ⟨x,hx⟩
  obtain ⟨h,L,J,H,tab,closed,books⟩ := board_numbers k n hk lt boardWin
  exact ⟨n,lt,fun G => ⟨_,L,J,H,valid_of_board tab rfl (show k < n from lt).le boardWin G⟩,
    h,L,J,H,tab,closed,books⟩

theorem internal_every {f : V} (hf : WoodinSequence f) (ρ : ℕ → NatObj V) :
    Arith.Fm.eval (binary V) Empty.elim ρ Arith.Relay.every := by
  apply (Arith.Relay.eval_every (binary V) ρ).2
  intro k hk
  obtain ⟨n,lt,win,_⟩ := full_book_horizons hf k hk
  exact ⟨n,lt,win⟩

end
end ReplaySteel.Internal.Numerals
