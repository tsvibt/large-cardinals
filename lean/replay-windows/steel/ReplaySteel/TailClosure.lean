module
public import ReplaySteel.Certificates

@[expose] public section
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
open Classical
variable {V : Type} [L.Structure V] [IsZFC V]
set_option maxHeartbeats 2000000

variable {U : Uniform.Spec (NatObj V)} {h G M k p a w i Z A C : NatObj V}
  {rec' : Record (NatObj V)} {l B R : V}

theorem output_word (tab : Tables h U) {s σ P r : V}
    (desc : Describes U.N.val U.D.val p.val a.val s σ P)
    (state : r ∈ states U.D.val) (pub : Visible U.N.val U.D.val w.val s σ r)
    {v u : NatObj V} (out : Uniform.output (binary V) U p a w (FullSuffix U.D h r) v u) :
    word U.N.val u.val = cut (output P r) U.N.val := by
  obtain ⟨_,ha,read⟩ := describes_iff.1 desc
  have digits : OutputDigits U.D U.N p u r := by
    refine ((uniform_output_iff U p a w _ v u (tab.reads state) ?_).1 out).2
    unfold Visible at pub
    by_cases e : s = ∅
    · rw [ite_eq_left (ha.1.2 e),ite_eq_left (ha.1.2 e),ha.reply_eq w v out.1]
      rwa [ite_eq_left e,ite_eq_left e] at pub
    rw [ite_eq_right (mt ha.1.1 e),ite_eq_right (mt ha.1.1 e),ha.reply_eq w v out.1]
    rwa [ite_eq_right e,ite_eq_right e] at pub
  apply SetModel.ext
  intro j
  rw [word,mem_sep,cut,mem_sep]
  apply and_congr_right
  intro hj
  let x : NatObj V := ⟨j,mem_omega_subset U.N.mem _ hj⟩
  rw [output,mem_sep,and_iff_right (show j ∈ (omega : V) from x.mem)]
  exact (digit_true u x).symm.trans ((digits x hj).trans (read x hj r state).symm)

theorem LiveAt.finish (tab : Tables h U) (marks : MarkTable U h G M)
    (dk : k ≤ U.D) (book : Books U.N.val U.D.val U.cap.val rec'.book.val (succ l) B)
    (rows : RowLog U.N.val rec'.rows.val l R)
    (live : LiveAt U h G k rec'.time l B R p a w U.D Z A) :
    Relay.Full.finish (binary V) U G M k rec' p a w Z A := by
  obtain ⟨_,t,S,s,σ,P,m,r,saves,⟨desc,hm,depth,state,pub⟩,eq,win⟩ := live
  have done' : m = ∅ := by
    rcases omega_cases hm with e|⟨j,hj,rfl⟩
    · exact e
    rw [addN_succ] at depth
    have bad : U.D.val ∈ succ (addN U.D.val j) :=
      (U.D.ord.mem_succ_iff (isOrd_of_mem_omega (addN_mem U.D.mem hj))).2 (subset_addN _ _)
    rw [depth] at bad
    exact (mem_irrefl _ bad).elim
  subst m
  obtain ⟨b,τ,c,legal,inspect,after⟩ := (tail_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 win
  intro v u out
  have ez : Z = FullSuffix U.D h r := NatObj.ext eq
  rw [ez] at out
  rw [← output_word tab desc state pub out] at after
  obtain ⟨q,sec⟩ := section_number U.N G u
  obtain ⟨g,pol⟩ := policy_number U.N b τ
  have newDesc : Describes U.N.val U.D.val q.val g.val b τ
      (app (game U.D U.N G) (word U.N.val u.val)) :=
    describes_iff.2 ⟨legal,pol,fun j hj _ hr => section_entry _ _ _ _ _ _ hj hr sec⟩
  obtain ⟨y,prior,tick,books⟩ := Books.insert book newDesc
  have side := (describes_iff.1 desc).2.1.1
  obtain ⟨z,oldRows,row,logs⟩ := RowLog.insert rows U.cap u side
  let cutTime : NatObj V := ⟨c,inspect.1⟩
  refine ⟨q,g,cutTime,y,z,sec,Rows.inspect (rec' := rec') (RowLog.rows rows U.cap)
    cutTime inspect,prior,tick,oldRows,row,(marks _ _).2 ?_⟩
  exact ⟨dk,inspect.2.2.1,succ l,_,t,S,_,books,saves,logs,after⟩

theorem LiveAt.check (tab : Tables h U) (marks : MarkTable U h G M)
    (dk : k ≤ U.D) (book : Books U.N.val U.D.val U.cap.val rec'.book.val (succ l) B)
    (rows : RowLog U.N.val rec'.rows.val l R)
    (nodes : NodeTable U h G k rec'.time l B R p a w C)
    (live : LiveAt U h G k rec'.time l B R p a w i Z A) :
    Relay.Full.check (binary V) U G M k rec' p a w C i Z A := by
  refine ⟨fun eq => ?_,fun hi => ?_⟩
  · subst i
    exact LiveAt.finish tab marks dk book rows live
  obtain ⟨_,t,S,s,σ,P,m,r,saves,pos,eq,win⟩ := live
  have ez : Z = FullSuffix i h r := NatObj.ext eq
  subst Z
  rcases omega_cases pos.2.1 with rfl|⟨j,hj,rfl⟩
  · have depth := pos.2.2.1
    rw [addN_zero] at depth
    exact (hi.ne (NatObj.ext depth)).elim
  obtain ⟨T,prior,hit,extended⟩ := Saves.insert (U := U) (h := h) saves hi pos
  obtain ⟨_,_,_,own,other⟩ := saved_step tab p a w i A _ _ _ _ _ _ _ _ _ _ _ _ hi
    pos.2.2.2.1 (describes_iff.1 pos.1).2.1.1 win
  have child (x Y : NatObj V)
      (e : Child U h i x Y (game U.D U.N G) k.val rec'.time.val l B t S R s P j r) :
      Uniform.node (probe V) C (next i) Y T :=
    (nodes _ _ _).2 ⟨next_le hi,_,_,s,σ,P,j,_,extended,Position.push_word pos hj x,e.1,e.2⟩
  refine ⟨T,prior,hit,fun ne => ?_,fun same x Y add => child x Y (other same x Y add)⟩
  obtain ⟨x,move⟩ := own ne
  exact ⟨x,fun Y add => child x Y (move Y add)⟩

theorem LiveAt.tail (tab : Tables h U) (marks : MarkTable U h G M)
    (dk : k ≤ U.D) (book : Books U.N.val U.D.val U.cap.val rec'.book.val (succ l) B)
    (rows : RowLog U.N.val rec'.rows.val l R)
    (live : LiveAt U h G k rec'.time l B R p a w i Z A) :
    Relay.Full.tail (binary V) U G M k rec' p a w i Z A := by
  obtain ⟨C,nodes⟩ := node_table U h G k rec'.time l B R p a w
  exact ⟨C,(nodes _ _ _).2 live,fun j Y T hit =>
    LiveAt.check tab marks dk book rows nodes ((nodes j Y T).1 hit)⟩

end
end ReplaySteel.Internal.Numerals
