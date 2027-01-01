module
public import ReplaySteel.Horizons

@[expose] public section

/-! Recover positive minimax equations from the refutation presentation.
Union of refutations is a refutation. Collection over the set of options
therefore gives one witness working against *all* refutations. -/

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal.Finite
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {n d F W L x : V}

def Wins (n d F C : V) : Prop := ∀ W, Closed n d F W → Win W C
def WinsTail (n d F C J : V) : Prop := ∀ W, Closed n d F W → Tail W C J

private def Plays (n W C l B t S : V) : Prop :=
  (∀ j, j ∈ succ l → ∀ w, w ∈ power n → Tail W C (app (app B j) w)) ∧
  (∀ j, j ∈ t → Tail W C (app S j))

private def Moves (n W k a l B t S R s P m i p : V) : Prop :=
  ((m ∈ (evs : V) ↔ s = ∅) ∧ ∃ z, z ∈ power n ∧ Next W k a l B t S R s P m i p z) ∨
  (¬ (m ∈ (evs : V) ↔ s = ∅) ∧ ∀ z, z ∈ power n → Next W k a l B t S R s P m i p z)

private def Rule (n d F W x : V) : Prop :=
  (∃ a l B t S R, x = opair ∅ (ctx ∅ a l B t S R)) ∨
  (∃ k a l B t S R, x = opair ∅ (ctx (succ k) a l B t S R) ∧
    Plays n W (ctx (succ k) a l B t S R) l B t S) ∨
  (∃ k a l B t S R s P m p,
    x = opair (succ ∅) (opair (ctx (succ k) a l B t S R) (job s P m ∅ p)) ∧
    Finish n d F W k a l B t S R s (cut (output P p) n)) ∨
  (∃ k a l B t S R s P m i p,
    x = opair (succ ∅) (opair (ctx (succ k) a l B t S R) (job s P m (succ i) p)) ∧
    Moves n W k a l B t S R s P m i p)

private theorem rule_iff : Closed n d F W ↔ ∀ x, Rule n d F W x → x ∉ W := by
  constructor
  · intro h x r
    rcases r with ⟨a,l,B,t,S,R,rfl⟩ | ⟨k,a,l,B,t,S,R,rfl,b,s⟩ |
      ⟨k,a,l,B,t,S,R,s,P,m,p,rfl,e⟩ | ⟨k,a,l,B,t,S,R,s,P,m,i,p,rfl,e⟩
    · exact h.1 _ _ _ _ _ _
    · exact h.2.1 _ _ _ _ _ _ _ b s
    · exact h.2.2.1 _ _ _ _ _ _ _ _ _ _ _ e
    · exact h.2.2.2 _ _ _ _ _ _ _ _ _ _ _ _ e
  intro h
  refine ⟨?_,?_,?_,?_⟩
  · intro a l B t S R
    exact h _ (.inl ⟨a,l,B,t,S,R,rfl⟩)
  · intro k a l B t S R b s
    exact h _ (.inr (.inl ⟨k,a,l,B,t,S,R,rfl,b,s⟩))
  · intro k a l B t S R s P m p e
    exact h _ (.inr (.inr (.inl ⟨k,a,l,B,t,S,R,s,P,m,p,rfl,e⟩)))
  · intro k a l B t S R s P m i p e
    exact h _ (.inr (.inr (.inr ⟨k,a,l,B,t,S,R,s,P,m,i,p,rfl,e⟩)))

private theorem weaker (sub : L ⊆ W) (r : Rule n d F W x) : Rule n d F L x := by
  rcases r with e | ⟨k,a,l,B,t,S,R,e,b,s⟩ |
    ⟨k,a,l,B,t,S,R,s,P,m,p,e,b,σ,c,hb,hc,w⟩ | ⟨k,a,l,B,t,S,R,s,P,m,i,p,e,y⟩
  · exact .inl e
  · exact .inr (.inl ⟨k,a,l,B,t,S,R,e,fun j hj w hw => mt (sub _) (b j hj w hw),
      fun j hj => mt (sub _) (s j hj)⟩)
  · exact .inr (.inr (.inl ⟨k,a,l,B,t,S,R,s,P,m,p,e,b,σ,c,hb,hc,mt (sub _) w⟩))
  · refine .inr (.inr (.inr ⟨k,a,l,B,t,S,R,s,P,m,i,p,e,?_⟩))
    rcases y with ⟨u,z,hz,w⟩ | ⟨u,w⟩
    · exact .inl ⟨u,z,hz,mt (sub _) w⟩
    · exact .inr ⟨u,fun z hz => mt (sub _) (w z hz)⟩

private theorem unfold_node (safe : ∀ L, Closed n d F L → x ∉ L) (cl : Closed n d F W) :
    Rule n d F W x := by
  by_contra no
  have h : Closed n d F (W ∪ upair x x) := by
    apply rule_iff.2
    intro y r hy
    have q := weaker (L := W) (fun _ t => mem_union.2 (.inl t)) r
    rw [mem_union,mem_upair,or_self] at hy
    rcases hy with hy | rfl
    · exact rule_iff.1 cl _ q hy
    · exact no q
  exact safe _ h (mem_union.2 (.inr (mem_upair.2 (.inl rfl))))

/-- One internal refutation detects every refutable node in a given set. -/
theorem cover (n d F X : V) :
    ∃ W, Closed n d F W ∧ ∀ x, x ∈ X → x ∉ W → ∀ L, Closed n d F L → x ∉ L := by
  have pick (z : V) (_ : z ∈ X) :
      ∃ L, Closed n d F L ∧ (z ∉ L → ∀ A, Closed n d F A → z ∉ A) := by
    by_cases e : ∀ A, Closed n d F A → z ∉ A
    · exact ⟨∅,blank _ _ _,fun _ => e⟩
    push Not at e
    obtain ⟨A,h,t⟩ := e
    exact ⟨A,h,fun u => (u t).elim⟩
  obtain ⟨g,_,hg⟩ := exists_fn (R := fun z L =>
    Closed n d F L ∧ (z ∉ L → ∀ A, Closed n d F A → z ∉ A)) X pick
  let W := bigU X (app g)
  have sub (z : V) (hz : z ∈ X) : app g z ⊆ W := by
    intro y hy
    rw [show W = bigU X (app g) from rfl,mem_bigU]
    exact ⟨z,hz,hy⟩
  refine ⟨W,rule_iff.2 ?_,fun z hz t => (hg z hz).2 (mt (sub z hz z) t)⟩
  intro y r hy
  unfold W at hy
  rw [mem_bigU] at hy
  obtain ⟨z,hz,t⟩ := hy
  exact rule_iff.1 (hg z hz).1 y (weaker (sub z hz) r) t

theorem win_zero (n d F a l B t S R : V) : Wins n d F (ctx ∅ a l B t S R) :=
  fun _ h => h.1 _ _ _ _ _ _

theorem win_step (n d F k a l B t S R : V) :
    Wins n d F (ctx (succ k) a l B t S R) ↔
    (∀ j, j ∈ succ l → ∀ w, w ∈ power n →
      WinsTail n d F (ctx (succ k) a l B t S R) (app (app B j) w)) ∧
    (∀ j, j ∈ t → WinsTail n d F (ctx (succ k) a l B t S R) (app S j)) := by
  constructor
  · intro h
    have all (W : V) (hw : Closed n d F W) : Plays n W (ctx (succ k) a l B t S R) l B t S := by
      have r := unfold_node (x := opair ∅ (ctx (succ k) a l B t S R)) h hw
      rcases r with ⟨_,_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,_,e,p⟩ |
        ⟨_,_,_,_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,e,_⟩
      · exact (succ_ne_empty _ (opair_inj.1 (opair_inj.1 e).2).1).elim
      · simp only [ctx,opair_inj] at e
        obtain ⟨_,eq,rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
        cases succ_inj eq
        exact p
      · exact (succ_ne_empty _ (opair_inj.1 e).1.symm).elim
      · exact (succ_ne_empty _ (opair_inj.1 e).1.symm).elim
    exact ⟨fun j hj w hw L e => (all L e).1 j hj w hw,fun j hj L e => (all L e).2 j hj⟩
  · rintro ⟨b,s⟩ L e
    exact e.2.1 _ _ _ _ _ _ _ (fun j hj w hw => b j hj w hw L e) (fun j hj => s j hj L e)

private def options (n : V) : V :=
  bigU (upair ∅ (succ (∅ : V))) fun s =>
    repl (power (entries s n)) fun σ => opair s σ

private theorem option_mem {s σ : V} (e : Legal n s σ) : opair s σ ∈ options n := by
  rw [options,mem_bigU]
  exact ⟨s,mem_upair.2 e.1,mem_repl_of_mem (mem_power.2 e.2)⟩

def After (n d F k l B t S R s w b σ c : V) : V :=
  ctx k c (succ l) (put B (succ l) (ticket n d b σ (app F w))) t S (put R l (opair s w))

/-- The actual row enters the record. Its word also supplies the
new designation. The inspection is on the earlier record alone. -/
theorem tail_zero (n d F k a l B t S R s P m p : V) :
    WinsTail n d F (ctx (succ k) a l B t S R) (job s P m ∅ p) ↔
    ∃ b σ c, Legal n b σ ∧ Inspect n R l a c ∧
      Wins n d F (After n d F k l B t S R s (cut (output P p) n) b σ c) := by
  constructor
  · intro h
    let w := cut (output P p) n
    let nodes := bigU (options n) fun u => repl omega fun c =>
      opair ∅ (After n d F k l B t S R s w (pfst u) (psnd u) c)
    obtain ⟨L,cl,all⟩ := cover n d F nodes
    have finish : Finish n d F L k a l B t S R s w := by
      have r := unfold_node (x := opair (succ ∅)
        (opair (ctx (succ k) a l B t S R) (job s P m ∅ p))) h cl
      rcases r with ⟨_,_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,_,e,_⟩ |
        ⟨_,_,_,_,_,_,_,_,_,_,_,e,f⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,e,_⟩
      · exact (succ_ne_empty _ (opair_inj.1 e).1).elim
      · exact (succ_ne_empty _ (opair_inj.1 e).1).elim
      · simp only [ctx,job,opair_inj] at e
        obtain ⟨_,⟨eq,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,_,rfl⟩ := e
        cases succ_inj eq
        exact f
      · simp only [job,opair_inj] at e
        exact (succ_ne_empty _ e.2.2.2.2.2.1.symm).elim
    obtain ⟨b,σ,c,legal,ok,win⟩ := finish
    refine ⟨b,σ,c,legal,ok,all _ ?_ win⟩
    unfold nodes
    rw [mem_bigU (by unfold After; prove_def)]
    refine ⟨_,option_mem legal,?_⟩
    rw [pfst_opair,psnd_opair,mem_repl (by unfold After; prove_def)]
    exact ⟨c,ok.1,rfl⟩
  · rintro ⟨b,σ,c,h,e,g⟩ L cl
    exact cl.2.2.1 _ _ _ _ _ _ _ _ _ _ _ ⟨b,σ,c,h,e,g L cl⟩

/-- The very same job is saved before either player's move. -/
def Continue (n d F k a l B t S R s P m i p z : V) : Prop :=
  WinsTail n d F (ctx (succ k) a l B (succ t) (put S t (job s P m (succ i) p)) R)
    (job s P (succ m) i (push p z))

theorem tail_step (n d F k a l B t S R s P m i p : V) :
    WinsTail n d F (ctx (succ k) a l B t S R) (job s P m (succ i) p) ↔
    ((m ∈ (evs : V) ↔ s = ∅) ∧ ∃ z, z ∈ power n ∧ Continue n d F k a l B t S R s P m i p z) ∨
    (¬ (m ∈ (evs : V) ↔ s = ∅) ∧ ∀ z, z ∈ power n → Continue n d F k a l B t S R s P m i p z) := by
  constructor
  · intro h
    let C := ctx (succ k) a l B (succ t) (put S t (job s P m (succ i) p)) R
    let node := fun z => opair (succ ∅) (opair C (job s P (succ m) i (push p z)))
    obtain ⟨L,cl,all⟩ := cover n d F (repl (power n) node)
    have cont (z : V) (hz : z ∈ power n) (e : Next L k a l B t S R s P m i p z) :
        Continue n d F k a l B t S R s P m i p z :=
      all (node z) (mem_repl_of_mem hz (by unfold node; prove_def)) e
    have move : Moves n L k a l B t S R s P m i p := by
      have r := unfold_node (x := opair (succ ∅)
        (opair (ctx (succ k) a l B t S R) (job s P m (succ i) p))) h cl
      rcases r with ⟨_,_,_,_,_,_,e⟩ | ⟨_,_,_,_,_,_,_,e,_⟩ |
        ⟨_,_,_,_,_,_,_,_,_,_,_,e,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,_,_,e,f⟩
      · exact (succ_ne_empty _ (opair_inj.1 e).1).elim
      · exact (succ_ne_empty _ (opair_inj.1 e).1).elim
      · simp only [job,opair_inj] at e
        exact (succ_ne_empty _ e.2.2.2.2.2.1).elim
      · simp only [ctx,job,opair_inj] at e
        obtain ⟨_,⟨eq,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,ei,rfl⟩ := e
        cases succ_inj eq
        cases succ_inj ei
        exact f
    rcases move with ⟨u,z,hz,e⟩ | ⟨u,e⟩
    · exact .inl ⟨u,z,hz,cont z hz e⟩
    · exact .inr ⟨u,fun z hz => cont z hz (e z hz)⟩
  · intro h L cl
    apply cl.2.2.2
    rcases h with ⟨u,z,hz,e⟩ | ⟨u,e⟩
    · exact .inl ⟨u,z,hz,e L cl⟩
    · exact .inr ⟨u,fun z hz => e z hz L cl⟩

/-- Board argument zero is the empty set of true positions. -/
def RWin (d k n : V) : Prop :=
  ∀ F, ∃ s σ, Legal n s σ ∧
    Wins n d F (ctx k k ∅ (put ∅ ∅ (ticket n d s σ (app F ∅))) ∅ ∅ ∅)

theorem feedback_iff {k : V} : Feedback n d k ↔ RWin d k n := by
  constructor
  · intro h A
    let nodes := repl (options n) fun u => opair ∅
      (ctx k k ∅ (put ∅ ∅ (ticket n d (pfst u) (psnd u) (app A ∅))) ∅ ∅ ∅)
    obtain ⟨L,cl,all⟩ := cover n d A nodes
    obtain ⟨s,σ,e,w⟩ := h A L cl
    refine ⟨s,σ,e,all _ ?_ w⟩
    unfold nodes
    rw [mem_repl]
    exact ⟨_,option_mem e,by rw [pfst_opair,psnd_opair]⟩
  · intro h A L cl
    obtain ⟨s,σ,e,w⟩ := h A
    exact ⟨s,σ,e,w L cl⟩

theorem internal_RW {f : V} (hf : WoodinSequence f) {d k : V}
    (hd : d ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    ∃ n, n ∈ (omega : V) ∧ k ∈ n ∧ RWin d k n := by
  obtain ⟨n,hn,lt,h⟩ := horizons hf hd hk
  exact ⟨n,hn,lt,feedback_iff.1 h⟩

end
end ReplaySteel.Internal.Finite
