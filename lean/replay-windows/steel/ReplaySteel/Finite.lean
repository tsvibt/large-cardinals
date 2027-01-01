module
public import ReplaySteel.Windows

@[expose] public section

/-! Internal finite feedback. Specify minimax by exclusion of coded
refutations. A refutation is a set of losing nodes closed downwards in
the game sense (at a Keeper node all options lose, at a Challenger node
some option loses). The clauses are written contrapositively. All nodes
and relations are sets in the model. No recursion in external Nat. -/

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal.Finite
noncomputable section
open Classical
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {M : ℕ}

/-- Append at index l. Lengths are maintained separately. -/
def put (B l x : V) : V := lam (succ l) fun i => if i = l then x else app B i

@[defn] theorem dput {B l x : (Fin M → V) → V}
    (hB : DT B) (hl : DT l) (hx : DT x) :
    DT fun c => put (B c) (l c) (x c) := by unfold put; prove_def

theorem last (B l x : V) : app (put B l x) l = x := by
  rw [put,app_lam (mem_succ.2 (.inr rfl)),ite_eq_left rfl]

theorem old {l i : V} (hi : i ∈ l) (B x : V) : app (put B l x) i = app B i := by
  rw [put,app_lam (mem_succ.2 (.inl hi)),ite_eq_right (show i ≠ l from
    fun e => mem_irrefl l (e ▸ hi))]

def job (s P m i p : V) : V := opair s (opair P (opair m (opair i p)))

@[defn] theorem djob {s P m i p : (Fin M → V) → V}
    (hs : DT s) (hP : DT P) (hm : DT m) (hi : DT i) (hp : DT p) :
    DT fun c => job (s c) (P c) (m c) (i c) (p c) := by unfold job; prove_def

def publicPair (s x y : V) : V := if s = ∅ then start x y else start y x

@[defn] theorem dpublicPair {s x y : (Fin M → V) → V}
    (hs : DT s) (hx : DT x) (hy : DT y) :
    DT fun c => publicPair (s c) (x c) (y c) := by unfold publicPair; prove_def

def ticket (n d s σ P : V) : V :=
  lam (power n) fun w => job s P ∅ d (publicPair s (reply s σ n w) w)

@[defn] theorem dticket {n d s σ P : (Fin M → V) → V}
    (hn : DT n) (hd : DT d) (hs : DT s) (hσ : DT σ) (hP : DT P) :
    DT fun c => ticket (n c) (d c) (s c) (σ c) (P c) := by unfold ticket; prove_def

/-- k rounds left, cut a, l rows and l+1 registrations, t saves. -/
def ctx (k a l B t S R : V) : V :=
  opair k (opair a (opair l (opair B (opair t (opair S R)))))

@[defn] theorem dctx {k a l B t S R : (Fin M → V) → V}
    (hk : DT k) (ha : DT a) (hl : DT l) (hB : DT B) (ht : DT t) (hS : DT S) (hR : DT R) :
    DT fun c => ctx (k c) (a c) (l c) (B c) (t c) (S c) (R c) := by unfold ctx; prove_def

def Win (W C : V) : Prop := opair ∅ C ∉ W

@[defn] theorem dWin {W C : (Fin M → V) → V}
    (hW : DT W) (hC : DT C) :
    DP fun c => Win (W c) (C c) := by unfold Win; prove_def

def Tail (W C J : V) : Prop := opair (succ ∅) (opair C J) ∉ W

@[defn] theorem dTail {W C J : (Fin M → V) → V}
    (hW : DT W) (hC : DT C) (hJ : DT J) :
    DP fun c => Tail (W c) (C c) (J c) := by unfold Tail; prove_def

def Legal (n s σ : V) : Prop :=
  (s = ∅ ∨ s = succ ∅) ∧ σ ⊆ entries s n

@[defn] theorem dLegal {n s σ : (Fin M → V) → V}
    (hn : DT n) (hs : DT s) (hσ : DT σ) :
    DP fun c => Legal (n c) (s c) (σ c) := by unfold Legal; prove_def

def Inspect (n R l a c : V) : Prop :=
  c ∈ (omega : V) ∧ a ∈ c ∧ c ⊆ n ∧ ∀ i, i ∈ l →
    (Hit (psnd (app R i)) a c ↔ pfst (app R i) = ∅)

@[defn] theorem dInspect {n R l a c : (Fin M → V) → V}
    (hn : DT n) (hR : DT R) (hl : DT l) (ha : DT a) (hc : DT c) :
    DP fun env => Inspect (n env) (R env) (l env) (a env) (c env) := by unfold Inspect; prove_def

def Next (W k a l B t S R s P m i p z : V) : Prop :=
  Tail W (ctx (succ k) a l B (succ t) (put S t (job s P m (succ i) p)) R)
    (job s P (succ m) i (push p z))

@[defn] theorem dNext {W k a l B t S R s P m i p z : (Fin M → V) → V}
    (hW : DT W) (hk : DT k) (ha : DT a) (hl : DT l) (hB : DT B) (ht : DT t)
    (hS : DT S) (hR : DT R) (hs : DT s) (hP : DT P) (hm : DT m) (hi : DT i) (hp : DT p) (hz : DT z) :
    DP fun c => Next (W c) (k c) (a c) (l c)
      (B c) (t c) (S c) (R c) (s c) (P c) (m c) (i c) (p c) (z c) := by unfold Next; prove_def

def Finish (n d F W k a l B t S R s w : V) : Prop :=
  ∃ b σ c, Legal n b σ ∧ Inspect n R l a c ∧
    Win W (ctx k c (succ l) (put B (succ l) (ticket n d b σ (app F w))) t S
      (put R l (opair s w)))

@[defn] theorem dFinish {n d F W k a l B t S R s w : (Fin M → V) → V}
    (hn : DT n) (hd : DT d) (hF : DT F) (hW : DT W) (hk : DT k) (ha : DT a)
    (hl : DT l) (hB : DT B) (ht : DT t) (hS : DT S) (hR : DT R) (hs : DT s) (hw : DT w) :
    DP fun c => Finish (n c) (d c) (F c) (W c) (k c)
      (a c) (l c) (B c) (t c) (S c) (R c) (s c) (w c) := by unfold Finish; prove_def

/-- Only the indicated moves are required, including the final
registration. A saved job stores its actual previous column prefixes. -/
def Closed (n d F W : V) : Prop :=
  (∀ a l B t S R, Win W (ctx ∅ a l B t S R)) ∧
  (∀ k a l B t S R,
    (∀ j, j ∈ succ l → ∀ w, w ∈ power n →
      Tail W (ctx (succ k) a l B t S R) (app (app B j) w)) →
    (∀ j, j ∈ t → Tail W (ctx (succ k) a l B t S R) (app S j)) →
    Win W (ctx (succ k) a l B t S R)) ∧
  (∀ k a l B t S R s P m p,
    Finish n d F W k a l B t S R s (cut (output P p) n) →
    Tail W (ctx (succ k) a l B t S R) (job s P m ∅ p)) ∧
  (∀ k a l B t S R s P m i p,
    (((m ∈ (evs : V) ↔ s = ∅) ∧ ∃ z, z ∈ power n ∧ Next W k a l B t S R s P m i p z) ∨
     (¬ (m ∈ (evs : V) ↔ s = ∅) ∧ ∀ z, z ∈ power n → Next W k a l B t S R s P m i p z)) →
    Tail W (ctx (succ k) a l B t S R) (job s P m (succ i) p))

@[defn] theorem dClosed {n d F W : (Fin M → V) → V}
    (hn : DT n) (hd : DT d) (hF : DT F) (hW : DT W) :
    DP fun c => Closed (n c) (d c) (F c) (W c) := by unfold Closed; prove_def

def Opening (n d k F W : V) : Prop :=
  ∃ s σ, Legal n s σ ∧
    Win W (ctx k k ∅ (put ∅ ∅ (ticket n d s σ (app F ∅))) ∅ ∅ ∅)

@[defn] theorem dOpening {n d k F W : (Fin M → V) → V}
    (hn : DT n) (hd : DT d) (hk : DT k) (hF : DT F) (hW : DT W) :
    DP fun c => Opening (n c) (d c) (k c) (F c) (W c) := by unfold Opening; prove_def

def Feedback (n d k : V) : Prop :=
  ∀ F W, Closed n d F W → Opening n d k F W

@[defn] theorem dFeedback {n d k : (Fin M → V) → V}
    (hn : DT n) (hd : DT d) (hk : DT k) :
    DP fun c => Feedback (n c) (d c) (k c) := by unfold Feedback; prove_def

theorem blank (n d F : V) : Closed n d F ∅ := by
  unfold Closed Win Tail
  exact ⟨fun _ _ _ _ _ _ => notMem_empty _,fun _ _ _ _ _ _ _ _ _ => notMem_empty _,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => notMem_empty _,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => notMem_empty _⟩

end
end ReplaySteel.Internal.Finite
