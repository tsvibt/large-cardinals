module
public import Replay.RelayCore
public import Replay.Unfold

@[expose] public section

/-! Read a feedback certificate as an actual ledger with a one-round
verdict. Even in a nonstandard host, only the d word moves of the
current play use external recursion. -/
set_option autoImplicit false
namespace Replay.Host.Relay
open Format (old turnAt residual holdsSave_mono)

variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}

/-- The output determines the section for the next ticket. -/
def Continue (B : Binary R) (ind : B.Induction) (h : R.Laws) (d : ℕ) (N G : X)
    (win : Verdict X X) (k : X) (s : Ledger X X) : Post X :=
  fun r S => ∃ P A b, sectionCode B N G r.word P ∧ Inspect R.digit N s b ∧
    win k (s.push (B.launch ind h N d P A) r S b)

/-- A play may start with any old ticket or resume at any saved boundary. -/
def Unfolds (B : Binary R) (ind : B.Induction) (h : R.Laws) (d : ℕ) (N G : X)
    (win : Verdict X X) : Prop :=
  ∀ k s, win (R.ops.next k) s →
    (∀ f, s.book f → ∀ w, Tail (f w).left (f w) [] (Continue B ind h d N G win k s)) ∧
    ∀ J, s.saved J → Tail J.left J [] (Continue B ind h d N G win k s)

def seed (K : X) (f : Ticket X) : Ledger X X :=
  ⟨K,fun g => g = f,fun _ => False,fun _ => False⟩

variable {F : Format B} {ind : B.Induction} {h : R.Laws}
  {G K V k p a w S : X} {s : Record X} {l : Ledger X X} {zs : List X} {jobs : List (Job X)}

private theorem finish_of_covers (c : F.Covers ind h s l) (done : finish F G V k s p a w zs S)
    (hz : zs.length = F.d) (oldS : old R s.saves S)
    (newS : ∀ J ∈ jobs, F.holdsSave ind h S J) :
    Continue B ind h F.d F.N G (F.verdict ind h V) k l
      (F.residual ind h p a w zs).row jobs := by
  obtain ⟨_,_,_,v,hv,ho⟩ := B.launch_spec ind h F.N F.d p a w
  have he : F.output p a w zs v (F.residual ind h p a w zs).row.word := by
    refine ⟨hv,?_⟩
    simpa only [residual,Job.row,List.append_nil,Binary.normalize_exact R F.d zs hz] using ho zs
  obtain ⟨P,A,t,b,r,hs,hc,hb,ht,hr,hrow,hm⟩ := done v _ he
  refine ⟨P,A,t,hs,c.inspect hc,_,hm,rfl,?_,?_,?_⟩
  · rintro g (rfl|hg)
    · exact ⟨P,A,ht,rfl⟩
    obtain ⟨u,y,hu,rfl⟩ := c.book g hg
    exact ⟨u,y,hb _ hu,rfl⟩
  · rintro J (hj|hj)
    · exact newS J hj
    · exact holdsSave_mono oldS (c.saves J hj)
  · rintro r' (rfl|hr')
    · exact ⟨a,hrow,rfl⟩
    obtain ⟨a',ha',he'⟩ := c.rows r' hr'
    exact ⟨a',hr _ ha',he'⟩

private theorem tail_of_covers (c : F.Covers ind h s l) {m : ℕ}
    (hf : fight F G V k s p a w m (turnAt zs.length) zs S)
    (hz : zs.length + m = F.d) (oldS : old R s.saves S)
    (newS : ∀ J ∈ jobs, F.holdsSave ind h S J) :
    Tail m (F.residual ind h p a w zs) jobs (Continue B ind h F.d F.N G
      (F.verdict ind h V) k l) := by
  induction m generalizing S jobs zs with
  | zero => exact finish_of_covers c hf hz oldS newS
  | succ m ih =>
    rw [fight] at hf
    obtain ⟨T,ht,hs,hyes,hno⟩ := hf
    let J := F.residual ind h p a w zs
    have keep : ∀ j ∈ J :: jobs, F.holdsSave ind h T j := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj'
      · exact ⟨p,a,w,zs,by omega,hs,rfl⟩
      · exact holdsSave_mono ht (newS _ hj')
    have aux (z : X) (he : fight F G V k s p a w m (!(turnAt zs.length)) (zs ++ [z]) T) :
        Tail m (J.next z) (J :: jobs) (Continue B ind h F.d F.N G
          (F.verdict ind h V) k l) := by
      rw [show J.next z = _ from F.residual_next ind h p a w zs z]
      apply ih _ (by simp; omega) (fun i hi => ht i (oldS i hi)) keep
      simpa only [List.length_append,List.length_singleton,turnAt] using he
    rw [Tail]
    split
    · rename_i e
      obtain ⟨z,he⟩ := hyes e.symm
      exact ⟨z,aux z he⟩
    · rename_i e
      exact fun z => aux z (hno (Ne.symm e) z)

theorem unfolds (hv : valid F G K V) (ind : B.Induction) (h : R.Laws) :
    Unfolds B ind h F.d F.N G (F.verdict ind h V) := by
  rintro k l ⟨⟨t,b,S,r⟩,hm,c⟩
  obtain ⟨older,replay⟩ := hv.2 k t b S r hm
  constructor
  · intro g hg w
    obtain ⟨p,a,ht,rfl⟩ := c.book g hg
    exact tail_of_covers c (zs := []) (older p a w ht) (Nat.zero_add _) (fun _ => id) (by simp)
  · intro J hj
    obtain ⟨p,a,w,zs,hz,hs,rfl⟩ := c.saves J hj
    exact tail_of_covers c (replay p a w zs hz hs) (Nat.add_sub_of_le hz.le)
      (fun _ => id) (by simp)

theorem initial (hv : valid F G K V) (ind : B.Induction) (h : R.Laws) :
    ∃ P A, sectionCode B F.N G R.ops.base P ∧
      F.verdict ind h V K (seed K (B.launch ind h F.N F.d P A)) := by
  obtain ⟨P,A,b,hs,ht,hm⟩ := hv.1
  exact ⟨P,A,hs,_,hm,rfl,fun _ e => ⟨P,A,ht,e⟩,fun _ e => e.elim,fun _ e => e.elim⟩

end Replay.Host.Relay
