module
public import Replay.Family

@[expose] public section

/-! A semantic lower consequence of the actual finite sentence Qd.
The residual requirements of the fair-history lemma are derived here,
not additional assumptions about the sequence of winning strategies. -/
set_option autoImplicit false
open Filter
namespace Replay.Product.Family
open Lower Upper
noncomputable section

variable {d : ℕ} (G : Family d)
abbrev Addr := Address Name Name Name

def launch : Launch Name Name Name := fun p a w =>
  ⟨bitLim (fun i => (G.pol a i).side),true,d,fun zs => .app 3 (p :: a :: w :: zs)⟩

def address (u : Addr) (i : ℕ) :=
  (G.tab u.1 i,G.pol u.2.1 i,G.word u.2.2.1 i,u.2.2.2.map fun w => G.word w i)

def job (u : Addr) (i : ℕ) := resume register (G.address u i)

def add (u : Addr) (z : Name) : Addr := (u.1,u.2.1,u.2.2.1,u.2.2.2 ++ [z])

theorem resume_add (u : Addr) (z : Name) :
    resume G.launch (add u z) = (resume G.launch u).next z := by
  simp [resume,add,List.foldl_append]

theorem job_add (u : Addr) (z : Name) (i : ℕ) :
    G.job (add u z) i = (G.job u i).next (G.word z i) := by
  simp [job,address,resume,add,List.foldl_append]

/-- Only side needs stabilization. The turn and the remaining depth are
fixed by the address. The output is the literal evaluation of a name. -/
theorem agree (u : Addr) :
    ∀ᶠ i in U, let J := resume G.launch u
               let F := G.job u i
               F.left = J.left ∧ F.side = J.side ∧ F.turn = J.turn ∧
               ∀ zs : List Name, F.out (zs.map fun z => G.word z i) = G.word (J.out zs) i := by
  rcases u with ⟨p,a,w,zs⟩
  induction zs using List.reverseRecOn with
  | nil =>
    apply (agrees (fun i => (G.pol a i).side)).mono
    intro i hi
    refine ⟨rfl,hi,rfl,fun zs => ?_⟩
    change (register (G.tab p i) (G.pol a i) (G.word w i)).out _ =
      G.word (.app 3 (p :: a :: w :: zs)) i
    simp only [word,tab,pol,eval,List.map_cons,op,List.map_map,Function.comp_def]
  | append_singleton zs z ih =>
    apply ih.mono
    rintro i ⟨hl,ha,ht,hout⟩
    let v : Addr := (p,a,w,zs)
    have ej := G.job_add v z i
    have er := G.resume_add v z
    dsimp only [add,v] at ej er
    dsimp only
    rw [ej,er]
    exact ⟨congrArg (· - 1) hl,ha,congrArg Bool.not ht,fun us => hout (z :: us)⟩

/-- Store an actual finite address witnessing each enabled residual. -/
def lift (x : Name) : View G.Tick Name where
  cut := G.now x
  front J := ∃ u : Addr, resume G.launch u = J ∧ ∀ᶠ i in U, (G.st x i).front (G.job u i)
  marked r := ∀ᶠ i in U, (G.st x i).marked ⟨r.side,G.word r.word i⟩

theorem lift_advance {x y : Name}
    (h : ∀ᶠ i in U, Advance readBit (G.st x i) (G.st y i)) :
    Advance G.digit (G.lift x) (G.lift y) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply loc_lt.mpr
    apply (h.and ((G.now_eq x).and (G.now_eq y))).mono
    rintro i ⟨hi,hx,hy⟩
    exact lt_of_eq_of_lt hx (lt_of_lt_of_eq hi.lt hy.symm)
  · rintro J ⟨u,he,hu⟩
    exact ⟨u,he,(h.and hu).mono fun _ ⟨hi,hf⟩ => hi.front _ hf⟩
  · intro r hr
    exact (h.and hr).mono fun _ ⟨hi,hf⟩ => hi.rows _ hf
  · intro r hr
    rw [show (G.lift x).cut = G.now x from rfl,show (G.lift y).cut = G.now y from rfl,
        G.window]
    constructor
    · intro hw
      obtain ⟨_,hi,hm,hh⟩ := (h.and (hr.and hw)).exists
      exact (hi.check _ hm).mp hh
    · intro ha
      exact (h.and hr).mono fun _ ⟨hi,hm⟩ => (hi.check _ hm).mpr ha

def Big (x : Name) : Prop :=
  (∀ᶠ i in U, Budget d (G.left x i) (G.st x i)) ∧
  (∀ k : ℕ, ∀ᶠ i in U, k ≤ G.left x i)

def Viable (s : View G.Tick Name) : Prop := ∃ x, G.lift x = s ∧ G.Big x

abbrev Query := Request Name Name Name

def Step (x y : Name) (q : (i : ℕ) → Ask d (G.size i)) :=
  ∀ᶠ i in U, Success (G.eval i x) (q i) (G.eval i y)

theorem perform {x y : Name} (h : G.Big x) (q : (i : ℕ) → Ask d (G.size i))
    (he : ∀ i, G.eval i y = execute (G.eval i x) (q i)) : G.Step x y q := by
  apply (h.1.and (h.2 5)).mono
  rintro i ⟨hb,hk⟩
  rw [he]
  exact execute_spec (q i) hb hk

theorem progress {x y : Name} {q : (i : ℕ) → Ask d (G.size i)}
    (h : G.Big x) (hh : G.Step x y q) :
    G.Viable (G.lift y) ∧ Advance G.digit (G.lift x) (G.lift y) ∧
      G.exp (G.lift x).cut ≤ (G.lift y).cut := by
  refine ⟨⟨y,rfl,hh.mono fun _ hi => hi.2.1,?_⟩,
    G.lift_advance (hh.mono fun _ hi => hi.2.2.1),?_⟩
  · intro k
    apply (hh.and (h.2 (k+3))).mono
    rintro i ⟨hi,hk⟩
    change k ≤ (G.eval i y).left
    rw [hi.1]
    unfold left at hk
    omega
  · apply loc_le.mpr
    apply (hh.and ((G.exp_eq (G.now x)).and ((G.now_eq x).and (G.now_eq y)))).mono
    rintro i ⟨hi,he,hx,hy⟩
    change coord (G.exp (G.now x)) i ≤ coord (G.now y) i
    rw [he,hx,hy]
    exact hi.2.2.2.1


theorem lifted_response {x y z : Name} {u : Addr}
    (hf : ∀ᶠ i in U, (G.st x i).front (G.job u i))
    (hh : G.Step x y (fun i => .inr (G.address u i,G.word z i))) :
    Respond (resume G.launch u) z (G.lift y) := by
  have hw : ∀ᶠ i in U,
      if (G.job u i).left = 0 then (G.st y i).marked (G.job u i).row
      else (G.st y i).front ((G.job u i).next
        (if (G.job u i).turn = (G.job u i).side then G.word y i else G.word z i)) :=
    (hh.and hf).mono fun _ ⟨hi,hf⟩ => hi.2.2.2.2 hf
  unfold Respond
  split <;> rename_i h0
  · apply (hw.and (G.agree u)).mono
    rintro i ⟨hi,hl,ha,_,ho⟩
    rw [ite_eq_left (hl.trans h0)] at hi
    unfold Job.row at hi
    rw [ha,show (G.job u i).out [] = _ from ho []] at hi
    exact hi
  · have child : (G.lift y).front ((resume G.launch u).next
        (if (resume G.launch u).turn = (resume G.launch u).side then y else z)) := by
      refine ⟨add u _,G.resume_add u _,?_⟩
      apply (hw.and (G.agree u)).mono
      rintro i ⟨hi,hl,ha,ht,_⟩
      rw [G.job_add]
      rw [hl,ite_eq_right h0,ht,ha] at hi
      split <;> simpa only [*,↓reduceIte] using hi
    split <;> rename_i ht
    · rw [ite_eq_left ht] at child
      exact ⟨y,child⟩
    · rwa [ite_eq_right ht] at child

theorem extendible : Extendible G.launch G.digit G.exp G.Viable := by
  classical
  rintro _ ⟨x,rfl,h⟩ q
  have reg (p : Name) :
      ∃ t, (G.Viable t ∧ Advance G.digit (G.lift x) t ∧ G.exp (G.lift x).cut ≤ t.cut) ∧
        Serve G.launch (G.lift x) (.inl p) t := by
    let y : Name := .app 1 [x,p]
    have hh : G.Step x y (fun i => .inl (G.tab p i)) :=
      G.perform h _ fun i => by simp [y,eval,op,tab]
    refine ⟨G.lift y,G.progress h hh,y,fun w => ⟨(p,y,w,[]),rfl,?_⟩⟩
    exact hh.mono fun i hi => hi.2.2.2.2 (G.word w i)
  rcases q with p|⟨a,z⟩
  · obtain ⟨t,⟨ht,ha,hg⟩,hq⟩ := reg p
    exact ⟨t,ht,ha,hg,hq⟩
  · by_cases hf : (G.lift x).front (resume G.launch a)
    · obtain ⟨u,he,hu⟩ := hf
      let y : Name := .app 2 (x :: u.1 :: u.2.1 :: u.2.2.1 :: z :: u.2.2.2)
      have hh : G.Step x y (fun i => .inr (G.address u i,G.word z i)) := by
        apply G.perform h
        intro i
        simp only [y,eval,List.map_cons,op,address,tab,word,pol,List.map_map,Function.comp_def]
      obtain ⟨ht,ha,hg⟩ := G.progress h hh
      refine ⟨G.lift y,ht,ha,hg,fun _ => ?_⟩
      rw [← he]
      exact G.lifted_response hu hh
    · obtain ⟨t,⟨ht,ha,hg⟩,_⟩ := reg default
      exact ⟨t,ht,ha,hg,fun e => (hf e).elim⟩

theorem bounded (s : View G.Tick Name) (hs : G.Viable s) : s.cut ≤ G.horizon := by
  obtain ⟨x,rfl,h⟩ := hs
  apply loc_le.mpr
  apply (h.1.and ((h.2 1).and ((G.now_eq x).and G.horizon_eq))).mono
  rintro i ⟨hb,hk,hx,hn⟩
  change coord (G.now x) i ≤ coord G.horizon i
  rw [hx,hn]
  obtain ⟨m,B,S,R,he,hw⟩ := hb
  rw [he]
  cases hj : G.left x i with
  | zero => omega
  | succ k =>
    rw [hj] at hw
    obtain ⟨b,_,_,_,hc,_⟩ := hw.step
    exact Nat.le_trans hc.1.le hc.2.1

def root : Name := .app 0 []

theorem initial_big (h : ∀ i, q d (i+1) (G.size i)) : G.Big root := by
  constructor
  · apply Eventually.of_forall
    intro i
    refine ⟨i+1,[],[],[],?_,?_⟩
    · simp [st,root,eval,op]
    · simpa [q,left,root,eval,op] using h i
  · intro k
    apply (large k).mono
    intro i hi
    simp only [left,root,eval,op]
    omega

theorem root_eq : (G.lift root).cut = G.start := by
  have H : ∀ᶠ i in U, coord (G.now root) i = coord G.start i := by
    apply ((G.now_eq root).and G.start_eq).mono
    rintro i ⟨hx,hy⟩
    rw [hx,hy]
    simp [root,st,eval,op,view]
  exact le_antisymm (loc_le.mpr (H.mono fun _ hi => hi.le))
    (loc_le.mpr (H.mono fun _ hi => hi.ge))

def Cut (I : G.Tick → Prop) : Prop :=
  I G.start ∧ (∀ x, I x → x < G.horizon) ∧
  (∀ x y, I x → y ≤ x → I y) ∧ (∀ x, I x → ∃ y, I y ∧ x < y) ∧
  (∀ x, I x → I (G.exp x))

theorem transfer (h : ∀ i, q d (i+1) (G.size i)) :
    ∃ I, G.Cut I ∧ DeterminedOn G.launch G.digit I := by
  obtain ⟨I,hs,hn,hd,hl,he,hw⟩ := common_cut G.extendible
    (show G.Viable (G.lift root) from ⟨root,rfl,G.initial_big h⟩)
    G.exp_mono G.horizon G.bounded
  rw [G.root_eq] at hs
  exact ⟨I,⟨hs,hn,hd,hl,he⟩,hw⟩

/-- The size function is chosen before any countable list of operations.
The cut may depend on that list. In particular putting a table generator
in the list works also on parameters named using earlier services. -/
theorem from_Qd (h : Qd d) :
    ∃ N : ℕ → ℕ, (∀ i, i+1 < N i ∧ q d (i+1) (N i)) ∧
      ∀ extra, let F : Family d := ⟨N,extra⟩
        ∃ I, F.Cut I ∧ DeterminedOn F.launch F.digit I := by
  have hh (i : ℕ) := h (i+1) (Nat.succ_pos i)
  obtain ⟨N,hN⟩ := Classical.skolem.mp hh
  exact ⟨N,hN,fun extra => transfer ⟨N,extra⟩ fun i => (hN i).2⟩

end
end Replay.Product.Family
