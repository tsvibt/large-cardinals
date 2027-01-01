module
public import Replay.Unfold
public import Replay.DiagonalCore

@[expose] public section

/-! Interpret a marked record at a fixed external depth d after a change
of names on tables. The record mentions f p wherever the ledger mentions p.
No injectivity assumption is required. A collision gives the verifier more
challenges to meet, and no new obligation on the simulated ledger. -/
set_option autoImplicit false
namespace Replay.Host.Diagonal
open Lower
open Format (old turnAt)
noncomputable section
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}
  (F : Format B) (f : X → X) (ind : B.Induction) (h : R.Laws)

def holdsSave (S : X) (J : Job X) : Prop :=
  ∃ p a w zs, List.length zs < F.d ∧ F.saved S (f p) a w zs ∧ J = F.residual ind h p a w zs

structure Covers (s : Record X) (l : Ledger X X) : Prop where
  time : l.time = s.time
  book : ∀ g, l.book g → ∃ p a, F.ticket s.book (f p) a ∧ g = B.launch ind h F.N F.d p a
  saves : ∀ J, l.saved J → holdsSave F f ind h s.saves J
  rows : ∀ r, l.rows r → ∃ a, F.row s.rows a r.word ∧ r.side = R.digit a R.ops.base

def verdict (V : X) : Verdict X X :=
  fun k l => ∃ s, F.marked V k s ∧ Covers F f ind h s l

variable {F f ind h} {V k P A p a w S : X} {s : Record X} {l : Ledger X X}
  {zs : List X} {jobs : List (Job X)}

theorem holdsSave_mono {T : X} {J : Job X} (e : old R S T)
    (hj : holdsSave F f ind h S J) : holdsSave F f ind h T J := by
  obtain ⟨p,a,w,zs,hz,hs,rfl⟩ := hj
  exact ⟨p,a,w,zs,hz,e _ hs,rfl⟩

theorem Covers.inspect {t : X} (c : Covers F f ind h s l) (check : F.inspect s t) :
    Inspect R.digit F.N l t := by
  refine ⟨c.time.symm ▸ check.1,check.2.1,fun r hr => ?_⟩
  obtain ⟨a,he,hb⟩ := c.rows r hr
  rw [hb,c.time]
  exact check.2.2 _ _ he

theorem Covers.finish (c : Covers F f ind h s l) (done : F.finish V k s (f P) A p a w zs S)
    (hz : zs.length = F.d) (oldS : old R s.saves S)
    (newS : ∀ J ∈ jobs, holdsSave F f ind h S J) :
    Continue R.digit F.N (verdict F f ind h V) k l
      (B.launch ind h F.N F.d P A) (F.residual ind h p a w zs).row jobs := by
  obtain ⟨_,_,_,v,hv,ho⟩ := B.launch_spec ind h F.N F.d p a w
  have he : F.output p a w zs v (F.residual ind h p a w zs).row.word := by
    refine ⟨hv,?_⟩
    simpa only [Format.residual,Job.row,List.append_nil,Binary.normalize_exact R F.d zs hz] using ho zs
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

/-- At the end of the visible prefix any extra saves made before the
final inspection still cover every boundary we need to retain. -/
theorem Covers.tail (c : Covers F f ind h s l) {m : ℕ}
    (hf : fight F f V k s P A p a w m (turnAt zs.length) zs S)
    (hz : zs.length + m = F.d) (oldS : old R s.saves S)
    (newS : ∀ J ∈ jobs, holdsSave F f ind h S J) :
    Tail m (F.residual ind h p a w zs) jobs (Continue R.digit F.N
      (verdict F f ind h V) k l (B.launch ind h F.N F.d P A)) := by
  induction m generalizing S jobs zs with
  | zero =>
    obtain ⟨T,ht,done⟩ := hf
    exact c.finish done hz (fun i hi => ht i (oldS i hi))
      (fun J hj => holdsSave_mono ht (newS J hj))
  | succ m ih =>
    rw [fight] at hf
    obtain ⟨T,ht,hs,hyes,hno⟩ := hf
    let J := F.residual ind h p a w zs
    have keep : ∀ j ∈ J :: jobs, holdsSave F f ind h T j := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj'
      · exact ⟨p,a,w,zs,by omega,hs,rfl⟩
      · exact holdsSave_mono ht (newS _ hj')
    have aux (z : X) (he : fight F f V k s P A p a w m (!(turnAt zs.length)) (zs ++ [z]) T) :
        Tail m (J.next z) (J :: jobs) (Continue R.digit F.N
          (verdict F f ind h V) k l (B.launch ind h F.N F.d P A)) := by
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


variable {U : Uniform.Spec X} {K : X} {d : ℕ}

/-- Ask for the registration of f P. An older registration or saved
boundary is challenged using the representative in the covering record. -/
theorem unfolds (h : R.Laws) (ind : B.Induction) (hv : Uniform.valid B U K V)
    (hd : Format.num R d ≤ U.D) (comp : Compress B U V d f) :
    Unfolds (B.launch ind h U.N d) R.digit U.N h.fuel
      (verdict (Format.mk (B := B) U.N U.cap d) f ind h V) := by
  rintro k l ⟨⟨t,b,S,r⟩,hm,c⟩ P
  obtain ⟨A,fresh,older,replay⟩ := hv.2.2 k t b S r hm (f P)
  refine ⟨A,?_,?_⟩
  · rintro g (rfl|hg) w
    · have hf := comp k _ P A P A w [] S (Nat.zero_le _) (fresh w)
      exact c.tail hf (Nat.zero_add _) (fun _ => id) (by simp)
    obtain ⟨p,a,ht,rfl⟩ := c.book g hg
    have hf := comp k _ P A p a w [] S (Nat.zero_le _) (older (f p) a w ht)
    exact c.tail hf (Nat.zero_add _) (fun _ => id) (by simp)
  · intro J hj
    obtain ⟨p,a,w,zs,hz,hs,rfl⟩ := c.saves J hj
    change zs.length < d at hz
    have hr := (prefix_closed h hv.1 hd zs hz.le).1
    have ht := replay (f p) a w _ _ ((Uniform.num_lt h hz).trans_le hd) hr hs
    have hf := comp k _ P A p a w zs S hz.le ht
    exact c.tail hf (Nat.add_sub_of_le hz.le) (fun _ => id) (by simp)

theorem initial (h : R.Laws) (ind : B.Induction) (hv : Uniform.valid B U K V) :
    verdict (Format.mk (B := B) U.N U.cap d) f ind h V K (start K) :=
  ⟨_,hv.2.1,rfl,fun _ e => e.elim,fun _ e => e.elim,fun _ e => e.elim⟩

/-- Conditional projection to depth d without traversing the
potentially nonstandard interval from d to the internal depth. -/
theorem internal (h : R.Laws) (ind : B.Induction) (big : h.fuel.Large K)
    (hv : Uniform.valid B U K V) (hd : Format.num R d ≤ U.D) (comp : Compress B U V d f) :
    InternalWin (B.launch ind h U.N d) R.digit R.exp U.N K :=
  B.internal_of_launch ind h (B.pairing ind h) U.N d big _
    (unfolds h ind hv hd comp) (initial h ind hv)

end
end Replay.Host.Diagonal
