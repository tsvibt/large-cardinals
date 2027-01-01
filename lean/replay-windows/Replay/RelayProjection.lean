module
public import Replay.RelayInterface
public import Replay.DiagonalCore

@[expose] public section

/-! Project a numerical feedback record to a ledger at a fixed depth.
Each real ticket or saved prefix has a start word and a section code.
Different section codes for the same word need only agree on the cells
queried by the launch. The new start is the actual output of that launch. -/
set_option autoImplicit false
namespace Replay.Host.Relay.Projection
open Uniform
open Format (old turnAt)
noncomputable section
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}
  (F : Format B) (G : X) (f : X → X) (ind : B.Induction) (h : R.Laws)

def kept (S : X) (J : Job X) : Prop :=
  ∃ u p a w zs, sectionCode B F.N G u p ∧ List.length zs < F.d ∧ F.saved S p a w zs ∧
    J = F.residual ind h (f u) a w zs

structure Covers (s : Record X) (l : Ledger X X) : Prop where
  time : l.time = s.time
  book : ∀ g, l.book g → ∃ u p a, sectionCode B F.N G u p ∧ F.ticket s.book p a ∧
    g = B.launch ind h F.N F.d (f u) a
  saves : ∀ J, l.saved J → kept F G f ind h s.saves J
  rows : ∀ r, l.rows r → ∃ a, F.row s.rows a r.word ∧ r.side = R.digit a R.ops.base

def verdict (V : X) : Verdict X X :=
  fun k l => ∃ s, F.marked V k s ∧ Covers F G f ind h s l

variable {F G f ind h} {V k u p a w S : X} {s : Record X} {l : Ledger X X}
  {zs : List X} {jobs : List (Job X)}

theorem kept_mono {T : X} {J : Job X} (e : old R S T)
    (hj : kept F G f ind h S J) : kept F G f ind h T J := by
  obtain ⟨u,p,a,w,zs,hp,hz,hs,rfl⟩ := hj
  exact ⟨u,p,a,w,zs,hp,hz,e _ hs,rfl⟩

theorem Covers.inspect {t : X} (c : Covers F G f ind h s l) (check : F.inspect s t) :
    Inspect R.digit F.N l t := by
  refine ⟨c.time.symm ▸ check.1,check.2.1,fun r hr => ?_⟩
  obtain ⟨a,he,hb⟩ := c.rows r hr
  rw [hb,c.time]
  exact check.2.2 _ _ he

theorem Covers.finish (c : Covers F G f ind h s l)
    (done : Relay.finish F G V k s (f u) a w zs S)
    (hz : zs.length = F.d) (oldS : old R s.saves S)
    (newS : ∀ J ∈ jobs, kept F G f ind h S J) :
    Next (fun x => B.launch ind h F.N F.d (f x)) R F.N (verdict F G f ind h V) k l
      (F.residual ind h (f u) a w zs).row jobs := by
  obtain ⟨_,_,_,v,hv,ho⟩ := B.launch_spec ind h F.N F.d (f u) a w
  have he : F.output (f u) a w zs v (F.residual ind h (f u) a w zs).row.word := by
    refine ⟨hv,?_⟩
    simpa only [Format.residual,Job.row,List.append_nil,Binary.normalize_exact R F.d zs hz] using ho zs
  obtain ⟨P,A,t,b,r,hs,hc,hb,ht,hr,hrow,hm⟩ := done v _ he
  refine ⟨A,t,c.inspect hc,_,hm,rfl,?_,?_,?_⟩
  · rintro g (rfl|hg)
    · exact ⟨_,P,A,hs,ht,rfl⟩
    obtain ⟨x,q,y,hq,hu,rfl⟩ := c.book g hg
    exact ⟨x,q,y,hq,hb _ hu,rfl⟩
  · rintro J (hj|hj)
    · exact newS J hj
    · exact kept_mono oldS (c.saves J hj)
  · rintro r' (rfl|hr')
    · exact ⟨a,hrow,rfl⟩
    obtain ⟨a',ha',he'⟩ := c.rows r' hr'
    exact ⟨a',hr _ ha',he'⟩

/-- Only a leaf at the visible depth needs a separate argument.
Further saves made while completing the physical play may still occur. -/
def EndRule (B : Binary R) (U : Spec X) (G V : X) (d : ℕ) (f : X → X) : Prop :=
  ∀ k s u p a w (zs : List X) S, sectionCode B U.N G u p → zs.length = d →
    Full.tail B U G V k s p a w (Format.num R zs.length) (code B U.N zs) S →
    ∃ T, old R S T ∧ Relay.finish (Format.mk (B := B) U.N U.cap d) G V k s (f u) a w zs T

variable {U : Spec X} {d : ℕ} {K : X}

abbrev front (B : Binary R) (U : Spec X) (d : ℕ) := Format.mk (B := B) U.N U.cap d

/-- Unfold exactly the visible moves. Every recursive call uses the
same board section and appends the opponent's actual word. -/
theorem Covers.tail {m : ℕ} (c : Covers (front B U d) G f ind h s l)
    (hc : closed B U) (hd : Format.num R d ≤ U.D) (endRule : EndRule B U G V d f)
    (hp : sectionCode B U.N G u p) (hz : m + zs.length = d)
    (ht : Full.tail B U G V k s p a w (Format.num R zs.length) (code B U.N zs) S)
    (oldS : old R s.saves S) (newS : ∀ J ∈ jobs, kept (front B U d) G f ind h S J) :
    Tail m ((front B U d).residual ind h (f u) a w zs) jobs
      (Next (fun x => B.launch ind h U.N d (f x)) R U.N (verdict (front B U d) G f ind h V) k l) := by
  induction m generalizing zs S jobs with
  | zero =>
    rw [Nat.zero_add] at hz
    obtain ⟨T,ho,done⟩ := endRule k s u p a w zs S hp hz ht
    exact c.finish done hz (fun i hi => ho i (oldS i hi))
      (fun J hj => kept_mono ho (newS J hj))
  | succ m ih =>
    obtain ⟨C,root,run⟩ := ht
    have lt : zs.length < d := by omega
    obtain ⟨T,ho,hs,one,all⟩ := (run _ _ _ root).2 ((num_lt h lt).trans_le hd)
    let J := (front B U d).residual ind h (f u) a w zs
    have keep : ∀ j ∈ J :: jobs, kept (front B U d) G f ind h T j := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj'
      · exact ⟨u,p,a,w,zs,hp,lt,hs,rfl⟩
      · exact kept_mono ho (newS _ hj')
    have child (x : X) (ha : ∀ Z', add B U (Format.num R zs.length) (code B U.N zs) x Z' →
        node R C (R.ops.next (Format.num R zs.length)) Z' T) :
        Tail m (J.next x) (J :: jobs)
          (Next (fun y => B.launch ind h U.N d (f y)) R U.N
            (verdict (front B U d) G f ind h V) k l) := by
      have hn := ha _ ((Diagonal.prefix_closed h hc hd zs lt.le).2 x)
      rw [show J.next x = _ from (front B U d).residual_next ind h (f u) a w zs x]
      apply ih (S := T) (by simp; omega) _ (fun i hi => ho i (oldS i hi)) keep
      rw [List.length_append,List.length_singleton]
      exact ⟨C,hn,run⟩
    have bit : R.digit (Format.num R zs.length) R.ops.base = zs.length.testBit 0 := by
      rw [num_eq h]
      exact h.numeral_digit zs.length 0
    rw [bit] at one all
    rw [Tail]
    split
    · rename_i e
      have own : R.digit a R.ops.base = turnAt zs.length := e.symm
      rw [turn] at own
      obtain ⟨x,hx⟩ := one (Bool.eq_not_iff.mp own)
      exact ⟨x,child x hx⟩
    · rename_i e
      have other : R.digit a R.ops.base ≠ turnAt zs.length := Ne.symm e
      rw [turn,ne_eq,Bool.eq_not_iff] at other
      exact fun x => child x (all (of_not_not other) x)


theorem ready (h : R.Laws) (ind : B.Induction) (hd : Format.num R d ≤ U.D)
    (hv : Full.valid B U G K V) (endRule : EndRule B U G V d f) :
    Ready (fun u => B.launch ind h U.N d (f u)) R U.N K := by
  refine ⟨verdict (front B U d) G f ind h V,?_,?_⟩
  · rintro k l ⟨⟨t,b,S,r⟩,hm,c⟩
    obtain ⟨older,resume⟩ := hv.2.2 k t b S r hm
    constructor
    · intro g hg w
      obtain ⟨u,p,a,hp,ht,rfl⟩ := c.book g hg
      exact c.tail hv.1 hd endRule hp (zs := []) (m := d) rfl (older p a w ht)
        (fun _ => id) (by simp)
    · intro J hj
      obtain ⟨u,p,a,w,zs,hp,hz,hs,rfl⟩ := c.saves J hj
      change zs.length < d at hz
      have hr := (Diagonal.prefix_closed h hv.1 hd zs hz.le).1
      have ht := resume p a w _ _ ((num_lt h hz).trans_le hd) hr hs
      exact c.tail hv.1 hd endRule hp (Nat.sub_add_cancel hz.le) ht
        (fun _ => id) (by simp)
  · obtain ⟨P,A,b,hp,ht,hm⟩ := hv.2.1
    exact ⟨A,_,hm,rfl,fun _ e => ⟨R.ops.base,P,A,hp,ht,e⟩,fun _ e => e.elim,fun _ e => e.elim⟩

end
end Replay.Host.Relay.Projection
