module
public import ReplaySteel.OmegaScope
public import ReplaySteel.OmegaPA
public import ReplaySteel.OmegaGraphs

@[expose] public section
/-! Truth under arbitrary assignments of internal numbers to free variables. -/
open FirstOrder FirstOrder.Language SetModel Replay.Refutation.Hilbert Replay.Host Replay.Host.Arith
open ReplaySteel.Transfer ReplaySteel.Internal.Numerals
namespace ReplaySteel.Interpret
variable {V : Type} [L.Structure V] [IsZFC V]
variable {v : ℕ → ℕ} {s : ℕ → V} {ρ : ℕ → NatObj V} {k l n o z : ℕ}

/-- Only the slots used by the current syntax need to agree. Aliasing of
slots is permitted wherever the assignment still agrees. -/
structure Matches (o n k : ℕ) (v : ℕ → ℕ) (s : ℕ → V) (ρ : ℕ → NatObj V) : Prop where
  bound : o < n
  dom : s o = omega
  slots : ∀ i, i < k → v i < n ∧ s (v i) = (ρ i).val

theorem Matches.mono (h : Matches o n k v s ρ) (e : l ≤ k) : Matches o n l v s ρ :=
  ⟨h.bound,h.dom,fun i hi => h.slots i (lt_of_lt_of_le hi e)⟩

theorem Matches.keep (h : Matches o n k v s ρ) (x : V) :
    Matches o (n+1) k v (assign s n x) ρ := by
  refine ⟨Nat.lt_succ_of_lt h.bound,(W.assign_lt _ _ h.bound).trans h.dom,fun i hi => ?_⟩
  obtain ⟨b,e⟩ := h.slots i hi
  exact ⟨Nat.lt_succ_of_lt b,(W.assign_lt _ _ b).trans e⟩

theorem Matches.bind (h : Matches o n (k-1) v s ρ) (x : NatObj V) :
    Matches o (n+1) k (push n v) (assign s n x.val) (push x ρ) := by
  have g := h.keep x.val
  refine ⟨g.bound,g.dom,fun i hi => ?_⟩
  cases i with
  | zero => exact ⟨Nat.lt_succ_self _,W.assign_same _ _ _⟩
  | succ i => exact g.slots i (by omega)

omit [IsZFC V] in
/-- Eliminate the two distinct fresh result names without changing any
of the slots of the original assignment. -/
theorem two_eval {p q : ℕ → W.Pred} {r : ℕ → ℕ → W.Pred} {x y : V}
    (hp : ∀ a b, (p n (n+2) : Form).eval rel (assign (assign s n a) (n+1) b) ↔ a = x)
    (hq : ∀ a b, (q (n+1) (n+2) : Form).eval rel (assign (assign s n a) (n+1) b) ↔ b = y) :
    (two p q r n).eval rel s ↔
      (r n (n+1) (n+2)).eval rel (assign (assign s n x) (n+1) y) := by
  simp only [two,W.exP_eval,W.conj_eval,hp,hq]
  constructor
  · rintro ⟨a,b,rfl,rfl,t⟩
    exact t
  exact fun t => ⟨x,y,rfl,rfl,t⟩

noncomputable abbrev raw (ρ : ℕ → NatObj V) := Tm.raw (probe V) (binary V).key ρ

theorem value_eval {t : Tm Empty} (ht : PA.PureTm t) (h : Matches o n t.arity v s ρ)
    (hz : z < n) : (value o v t z n).eval rel s ↔ s z = (raw ρ t).val := by
  induction t generalizing n z s with
  | var i => rw [value,W.eqv_eval,(h.slots i (Nat.lt_succ_self _)).2]; rfl
  | zero => rw [value,W.zero_eval _ _ hz,empty_iff]; rfl
  | param e => exact e.elim
  | power | key | dec => exact ht.elim
  | next a ih =>
    rw [value,W.exP_eval]
    have e (x : V) : (value o v a n (n+1)).eval rel (assign s n x) ↔ x = (raw ρ a).val :=
      (ih ht (h.keep x) (Nat.lt_succ_self _)).trans (by rw [W.assign_same])
    simp only [W.conj_eval,e,exists_eq_left,W.successor_eval _ _ (Nat.lt_succ_self n)
      (Nat.lt_succ_of_lt hz),W.assign_same,W.assign_lt _ _ hz,successor_iff]
    rfl
  | add a b ih jh | mul a b ih jh =>
    have ha : Matches o n a.arity v s ρ := h.mono (le_max_left _ _)
    have hb : Matches o n b.arity v s ρ := h.mono (le_max_right _ _)
    have ea (x y : V) := ih ht.1 ((ha.keep x).keep y) (z := n) (by omega)
    have eb (x y : V) := jh ht.2 ((hb.keep x).keep y) (z := n+1) (by omega)
    simp only [W.assign_lt _ _ (Nat.lt_succ_self n),W.assign_same] at ea eb
    rw [value,two_eval ea eb]
    have ho := h.bound
    simp (disch := omega) only [sumP_eval,productP_eval,W.assign_same,W.assign_lt,h.dom]
    first
    | exact sum_iff (raw ρ a).mem (raw ρ b).mem
    | exact product_iff (raw ρ a).mem (raw ρ b).mem

theorem formula_eval {p : Fm Empty} (hp : PA.Pure p) (h : Matches o n p.arity v s ρ) :
    (formula o v p n).eval rel s ↔ Fm.raw (probe V) (binary V).key ρ p := by
  induction p generalizing v n s ρ with
  | bit | same => exact hp.elim
  | lt a b | eq a b =>
    have ha : Matches o n a.arity v s ρ := h.mono (le_max_left _ _)
    have hb : Matches o n b.arity v s ρ := h.mono (le_max_right _ _)
    have ea (x y : V) := value_eval hp.1 ((ha.keep x).keep y) (z := n) (by omega)
    have eb (x y : V) := value_eval hp.2 ((hb.keep x).keep y) (z := n+1) (by omega)
    simp only [W.assign_lt _ _ (Nat.lt_succ_self n),W.assign_same] at ea eb
    rw [formula,two_eval ea eb]
    simp only [W.mem_eval,W.eqv_eval,W.assign_lt _ _ (Nat.lt_succ_self n),W.assign_same]
    first
    | rfl
    | exact ⟨NatObj.ext,fun e => congrArg NatObj.val e⟩
  | neg p ih => exact not_congr (ih hp h)
  | conj p q ih jh =>
    rw [formula,W.conj_eval,Fm.raw]
    exact and_congr (ih hp.1 (h.mono (le_max_left _ _))) (jh hp.2 (h.mono (le_max_right _ _)))
  | imp p q ih jh =>
    rw [formula,W.imp_eval,Fm.raw]
    exact imp_congr (ih hp.1 (h.mono (le_max_left _ _))) (jh hp.2 (h.mono (le_max_right _ _)))
  | all p ih =>
    simp only [formula,W.allP_eval,W.imp_eval,W.mem_eval,W.assign_same,
      W.assign_lt _ _ h.bound,h.dom,Fm.raw]
    exact ⟨fun g x => (ih hp (h.bind x)).1 (g x.val x.mem),
      fun g x hx => (ih hp (h.bind ⟨x,hx⟩)).2 (g _)⟩
  | ex p ih =>
    simp only [formula,W.exP_eval,W.conj_eval,W.mem_eval,W.assign_same,
      W.assign_lt _ _ h.bound,h.dom,Fm.raw]
    exact ⟨fun ⟨x,hx,t⟩ => ⟨_,(ih hp (h.bind ⟨x,hx⟩)).1 t⟩,
      fun ⟨x,t⟩ => ⟨x.val,x.mem,(ih hp (h.bind x)).2 t⟩⟩

/-- Give the first p.arity slots to the free numbers, then bind ω.
Translation to pure PA first covers even the expanded binary language. -/
def expanded (p : Fm Empty) : Form :=
  W.exP (fun o => W.conj (W.omega o) (formula o id (PA.translate p))) p.arity

theorem expanded_every : expanded Arith.Relay.every = feedback := by
  unfold expanded
  rw [Arith.Relay.every_closed]
  rfl

theorem expanded_eval (p : Fm Empty) (s : ℕ → V) (ρ : ℕ → NatObj V)
    (hs : ∀ i, i < p.arity → s i = (ρ i).val) :
    (expanded p).eval rel s ↔ Fm.raw (probe V) (binary V).key ρ p := by
  simp only [expanded,W.exP_eval,W.conj_eval,W.omega_eval _ _ (Nat.lt_succ_self p.arity),
    W.assign_same,omega_iff,exists_eq_left]
  have m : Matches p.arity (p.arity+1) (PA.translate p).arity id
      (assign s p.arity omega) ρ := by
    refine ⟨Nat.lt_succ_self _,W.assign_same _ _ _,fun i hi => ?_⟩
    have b := lt_of_lt_of_le hi (PA.arity_translate p)
    exact ⟨Nat.lt_succ_of_lt b,(W.assign_lt _ _ b).trans (hs i b)⟩
  exact (formula_eval (PA.pure_translate p) m).trans
    ((omega_translate ρ p).trans (Fm.raw_eval (binary V) ρ p).symm)

theorem sentence_eval {p : Fm Empty} (hp : PA.Pure p) (hc : p.arity = 0)
    (s : ℕ → V) (ρ : ℕ → NatObj V) :
    (sentence p).eval rel s ↔ Fm.raw (probe V) (binary V).key ρ p := by
  simp only [sentence,W.exP_eval,W.conj_eval,W.omega_eval _ _ (Nat.lt_succ_self 0),
    W.assign_same,omega_iff,exists_eq_left]
  exact formula_eval hp ⟨Nat.lt_succ_self _,W.assign_same _ _ _,fun i hi => by omega⟩

theorem feedback_eval (s : ℕ → V) (ρ : ℕ → NatObj V) :
    feedback.eval rel s ↔ Fm.raw (probe V) (binary V).key ρ PA.feedback :=
  sentence_eval PA.feedback_closed.1 PA.feedback_closed.2 s ρ

end ReplaySteel.Interpret
