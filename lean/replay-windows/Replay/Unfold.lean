module
public import Replay.Certificate

@[expose] public section

/-! Soundness of the host's numerical verifier. A record need only cover
the actual history. Extra bits in a book, a save set or the row set give
the challenger more options or require additional inspections. -/
set_option autoImplicit false
namespace Replay.Host.Format
open Lower
noncomputable section
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}
  (F : Format B) (ind : B.Induction) (h : R.Laws)

def residual (p a w : X) (zs : List X) : Job X :=
  ⟨R.digit a R.ops.base,turnAt zs.length,F.d - zs.length,
    fun us => (B.launch ind h F.N F.d p a w).out (zs ++ us)⟩

theorem residual_next (p a w : X) (zs : List X) (z : X) :
    (F.residual ind h p a w zs).next z = F.residual ind h p a w (zs ++ [z]) := by
  simp [Job.next,residual,turnAt,Nat.sub_sub]

def holdsSave (S : X) (J : Job X) : Prop :=
  ∃ p a w zs, List.length zs < F.d ∧ F.saved S p a w zs ∧ J = F.residual ind h p a w zs

structure Covers (s : Record X) (l : Ledger X X) : Prop where
  time : l.time = s.time
  book : ∀ g, l.book g → ∃ p a, F.ticket s.book p a ∧ g = B.launch ind h F.N F.d p a
  saves : ∀ J, l.saved J → F.holdsSave ind h s.saves J
  rows : ∀ r, l.rows r → ∃ a, F.row s.rows a r.word ∧ r.side = R.digit a R.ops.base

def verdict (V : X) : Verdict X X :=
  fun k l => ∃ s, F.marked V k s ∧ F.Covers ind h s l

variable {F ind h} {V k P A p a w S : X} {s : Record X} {l : Ledger X X}
  {zs : List X} {jobs : List (Job X)}

theorem holdsSave_mono {T : X} {J : Job X} (e : old R S T)
    (hj : F.holdsSave ind h S J) : F.holdsSave ind h T J := by
  obtain ⟨p,a,w,zs,hz,hs,rfl⟩ := hj
  exact ⟨p,a,w,zs,hz,e _ hs,rfl⟩

theorem Covers.inspect {t : X} (c : F.Covers ind h s l) (check : F.inspect s t) :
    Inspect R.digit F.N l t := by
  refine ⟨c.time.symm ▸ check.1,check.2.1,fun r hr => ?_⟩
  obtain ⟨a,he,hb⟩ := c.rows r hr
  rw [hb,c.time]
  exact check.2.2 _ _ he

theorem Covers.finish (c : F.Covers ind h s l) (done : F.finish V k s P A p a w zs S)
    (hz : zs.length = F.d) (oldS : old R s.saves S)
    (newS : ∀ J ∈ jobs, F.holdsSave ind h S J) :
    Continue R.digit F.N (F.verdict ind h V) k l
      (B.launch ind h F.N F.d P A) (F.residual ind h p a w zs).row jobs := by
  obtain ⟨_,_,_,v,hv,ho⟩ := B.launch_spec ind h F.N F.d p a w
  have he : F.output p a w zs v (F.residual ind h p a w zs).row.word := by
    refine ⟨hv,?_⟩
    simpa only [residual,Job.row,List.append_nil,Binary.normalize_exact R F.d zs hz] using ho zs
  obtain ⟨t,b,r,hc,hb,ht,hr,hrow,hm⟩ := done v _ he
  refine ⟨t,c.inspect hc,_,hm,rfl,?_,?_,?_⟩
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


theorem Covers.tail (c : F.Covers ind h s l) {m : ℕ}
    (hf : F.fight V k s P A p a w m (turnAt zs.length) zs S)
    (hz : zs.length + m = F.d) (oldS : old R s.saves S)
    (newS : ∀ J ∈ jobs, F.holdsSave ind h S J) :
    Tail m (F.residual ind h p a w zs) jobs (Continue R.digit F.N
      (F.verdict ind h V) k l (B.launch ind h F.N F.d P A)) := by
  induction m generalizing S jobs zs with
  | zero => exact c.finish hf hz oldS newS
  | succ m ih =>
    rw [fight] at hf
    obtain ⟨T,ht,hs,hyes,hno⟩ := hf
    let J := F.residual ind h p a w zs
    have keep : ∀ j ∈ J :: jobs, F.holdsSave ind h T j := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj'
      · exact ⟨p,a,w,zs,by omega,hs,rfl⟩
      · exact holdsSave_mono ht (newS _ hj')
    have aux (z : X) (he : F.fight V k s P A p a w m (!(turnAt zs.length)) (zs ++ [z]) T) :
        Tail m (J.next z) (J :: jobs) (Continue R.digit F.N
          (F.verdict ind h V) k l (B.launch ind h F.N F.d P A)) := by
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

theorem unfolds {K : X} (hv : F.valid K V) (ind : B.Induction) (h : R.Laws) :
    Unfolds (B.launch ind h F.N F.d) R.digit F.N h.fuel (F.verdict ind h V) := by
  rintro k l ⟨⟨t,b,S,r⟩,hm,c⟩ P
  obtain ⟨A,fresh,older,replay⟩ := hv.2 k t b S r hm P
  refine ⟨A,?_,?_⟩
  · rintro g (rfl|hg) w
    · exact c.tail (zs := []) (fresh w) (Nat.zero_add _) (fun _ => id) (by simp)
    obtain ⟨p,a,ht,rfl⟩ := c.book g hg
    exact c.tail (zs := []) (older p a w ht) (Nat.zero_add _) (fun _ => id) (by simp)
  · intro J hj
    obtain ⟨p,a,w,zs,hz,hs,rfl⟩ := c.saves J hj
    exact c.tail (replay p a w zs hz hs) (Nat.add_sub_of_le hz.le) (fun _ => id) (by simp)

theorem initial {K : X} (hv : F.valid K V) (ind : B.Induction) (h : R.Laws) :
    F.verdict ind h V K (start K) :=
  ⟨_,hv.1,rfl,fun _ e => e.elim,fun _ e => e.elim,fun _ e => e.elim⟩

theorem internal {K : X} (hv : F.valid K V) (ind : B.Induction) (h : R.Laws)
    (big : h.fuel.Large K) :
    InternalWin (B.launch ind h F.N F.d) R.digit R.exp F.N K :=
  B.internal_of_launch ind h (B.pairing ind h) F.N F.d big _
    (unfolds hv ind h) (initial hv ind h)

end
end Replay.Host.Format
