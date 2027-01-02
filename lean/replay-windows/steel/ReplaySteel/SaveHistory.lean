module
public import ReplaySteel.SavedNumber

@[expose] public section
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
open Classical
variable {V : Type} [L.Structure V] [IsZFC V]
set_option maxHeartbeats 2000000

@[defn] theorem dtNumPair {m : ℕ} {a b : (Fin m → V) → V} (ha : DT a) (hb : DT b) :
    DT fun c => pair (a c) (b c) := by unfold pair; prove_def

/- The history predicates are formulas over V. In particular, quantification
over addresses does not require a satisfaction predicate for NatObj. -/
def Describes (n d p a s σ P : V) : Prop :=
  Legal n s σ ∧ (Bit a ∅ ↔ s = ∅) ∧
  (∀ w, w ∈ (omega : V) → ∀ j, j ∈ n →
    (Bit a (key (obs s j) (word (obs s j) w)) ↔ j ∈ reply s σ n (word n w))) ∧
  ∀ j, j ∈ n → ∀ r, r ∈ states d →
    (opair j (app r j) ∈ P ↔ Bit p (pair j (pack d j (app r j) ∅)))

@[defn] theorem dpDescribes {M : ℕ} {n d p a s σ P : (Fin M → V) → V}
    (hn : DT n) (hd : DT d) (hp : DT p) (ha : DT a) (hs : DT s) (hσ : DT σ) (hP : DT P) :
    DP fun e => Describes (n e) (d e) (p e) (a e) (s e) (σ e) (P e) := by
  unfold Describes
  prove_def

def Visible (n i w s σ r : V) : Prop :=
  Public i (if s = ∅ then reply s σ n (word n w) else word n w)
    (if s = ∅ then word n w else reply s σ n (word n w)) r

@[defn] theorem dpVisible {M : ℕ} {n i w s σ r : (Fin M → V) → V}
    (hn : DT n) (hi : DT i) (hw : DT w) (hs : DT s) (hσ : DT σ) (hr : DT r) :
    DP fun e => Visible (n e) (i e) (w e) (s e) (σ e) (r e) := by
  unfold Visible Public stack peel pair
  prove_def

def Position (n d p a w i s σ P m r : V) : Prop :=
  Describes n d p a s σ P ∧ m ∈ (omega : V) ∧ addN i m = d ∧
  r ∈ states i ∧ Visible n i w s σ r

@[defn] theorem dpPosition {M : ℕ} {n d p a w i s σ P m r : (Fin M → V) → V}
    (hn : DT n) (hd : DT d) (hp : DT p) (ha : DT a) (hw : DT w) (hi : DT i) (hs : DT s) (hσ : DT σ) (hP : DT P) (hm : DT m) (hr : DT r) :
    DP fun e => Position (n e) (d e) (p e) (a e) (w e) (i e) (s e) (σ e) (P e) (m e) (r e) := by
  unfold Position
  prove_def

def Saves (n d c h A t S : V) : Prop :=
  ∀ z, z ∈ (omega : V) → Bit A z →
    ∃ j, j ∈ t ∧ ∃ p, p ∈ (omega : V) ∧ ∃ a, a ∈ (omega : V) ∧
    ∃ w, w ∈ (omega : V) ∧ ∃ i, i ∈ d ∧ ∃ s σ P m r,
      Position n d p a w i s σ P m r ∧ app S j = job s P i m r ∧
      z = pair i (pair (key c (word c p)) (pair (key c (word c a))
        (pair (key n (word n w)) (suffix i h r ∅))))

@[defn] theorem dpSaves {M : ℕ} {n d c h A t S : (Fin M → V) → V}
    (hn : DT n) (hd : DT d) (hc : DT c) (hh : DT h) (hA : DT A) (ht : DT t) (hS : DT S) :
    DP fun e => Saves (n e) (d e) (c e) (h e) (A e) (t e) (S e) := by
  unfold Saves
  prove_def
variable {n d h p a w i A : NatObj V} {s σ P m r t S : V}

theorem describes_iff :
    Describes n.val d.val p.val a.val s σ P ↔ Legal n.val s σ ∧ PolicyCode n s σ a ∧
      ∀ j : NatObj V, j < n → ∀ y, y ∈ states d.val →
        (opair j.val (app y j.val) ∈ P ↔ Bit p.val (pair j.val (pack d.val j.val (app y j.val) ∅))) := by
  have side : ((probe V).digit a zero = true ↔ s = ∅) ↔ (Bit a.val ∅ ↔ s = ∅) :=
    iff_congr (digit_true a zero) Iff.rfl
  have read (e : (probe V).digit a zero = true ↔ s = ∅) (v j : NatObj V) :
      (binary V).move ((probe V).digit a zero) a v j = true ↔
        Bit a.val (key (obs s j.val) (word (obs s j.val) v.val)) := by
    change digitN a (prefixKey v (if (probe V).digit a zero then j else next j)) = true ↔ _
    rw [digit_true,obs]
    by_cases x : s = ∅
    · rw [ite_eq_left x,ite_eq_left (e.2 x)]
      rfl
    rw [ite_eq_right x,ite_eq_right (mt e.1 x)]
    rfl
  constructor
  · rintro ⟨l,b,f,g⟩
    exact ⟨l,⟨side.2 b,fun v j hj => (read (side.2 b) v j).trans (f _ v.mem _ hj)⟩,
      fun j hj => g _ hj⟩
  rintro ⟨l,b,g⟩
  refine ⟨l,side.1 b.1,?_,fun j hj => g ⟨j,mem_omega_subset n.mem _ hj⟩ hj⟩
  intro v hv j hj
  let k : NatObj V := ⟨j,mem_omega_subset n.mem _ hj⟩
  exact (read b.1 ⟨v,hv⟩ k).symm.trans (b.2 _ k hj)

theorem Describes.alias {q b : NatObj V} (e : Describes n.val d.val p.val a.val s σ P)
    (ep : prefixKey p (capacity n d) = prefixKey q (capacity n d))
    (ea : prefixKey a (capacity n d) = prefixKey b (capacity n d)) :
    Describes n.val d.val q.val b.val s σ P := by
  obtain ⟨l,f,g⟩ := describes_iff.1 e
  refine describes_iff.2 ⟨l,policy_congr f ea,fun j hj y hy => (g j hj y hy).trans ?_⟩
  let k : NatObj V := ⟨_,pair_mem j.mem (pack_mem d.mem j.mem (app y j.val) empty_mem_omega)⟩
  exact (digit_true p k).symm.trans ((iff_of_eq (congrArg (· = true)
    (low_eq ep k (pack_bound hj d _)))).trans (digit_true q k))

theorem saves_empty (n d c h : V) : Saves n d c h ∅ ∅ ∅ :=
  fun _ hz b => (zero_bit hz b).elim

theorem Saves.insert {U : Uniform.Spec (NatObj V)} (e : Saves U.N.val U.D.val U.cap.val h.val A.val t S)
    (hi : i < U.D) (pos : Position U.N.val U.D.val p.val a.val w.val i.val s σ P m r) :
    ∃ T, Format.old (probe V) A T ∧ Uniform.saved (binary V) U T p a w i (FullSuffix i h r) ∧
      Saves U.N.val U.D.val U.cap.val h.val T.val (succ t) (put S t (job s P i.val m r)) := by
  let z := (probe V).pair i ((probe V).pair (prefixKey p U.cap)
    ((probe V).pair (prefixKey a U.cap) ((probe V).pair (prefixKey w U.N) (FullSuffix i h r))))
  obtain ⟨T,prior,read⟩ := insert_digit A z
  refine ⟨T,prior,(read z).2 (.inr rfl),fun y hy b => ?_⟩
  rcases (read ⟨y,hy⟩).1 ((digit_true _ _).2 b) with prev|eq
  · obtain ⟨j,hj,f,hf,g,hg,v,hv,l,hl,u,τ,Q,k,x,ok,atj,code⟩ :=
      e y hy ((digit_true _ _).1 prev)
    exact ⟨j,mem_succ.2 (.inl hj),f,hf,g,hg,v,hv,l,hl,u,τ,Q,k,x,ok,by rw [old hj,atj],code⟩
  exact ⟨t,mem_succ.2 (.inr rfl),_,p.mem,_,a.mem,_,w.mem,_,hi,s,σ,P,m,r,pos,last _ _ _,
    congrArg NatObj.val eq⟩


abbrev link (x y : NatObj V) := (probe V).pair x y

theorem link_le {x y u v : NatObj V} (hx : x ≤ u) (hy : y ≤ v) : link x y ≤ link u v :=
  pair_mono x.mem y.mem u.mem v.mem hx hy

def keyMax (c : NatObj V) : NatObj V := ⟨_,pow_mem (succ_mem_omega c.mem)⟩

theorem key_le (x c : NatObj V) : prefixKey x c ≤ keyMax c := by
  apply (keyMax c).ord.1
  apply (below_pow (succ_mem_omega c.mem) _ (prefixKey x c).mem).2
  intro j hj b
  rcases (prefix_bit x c ⟨j,hj⟩).1 b with l|e
  · exact mem_succ.2 (.inl l.1)
  exact mem_succ.2 (.inr (congrArg NatObj.val e))

def suffixMax (h d : NatObj V) : NatObj V := ⟨_,limit_mem (succ_mem_omega h.mem) d.mem⟩

theorem full_le (le : i ≤ d) (h : NatObj V) (r : V) : FullSuffix i h r ≤ suffixMax h d :=
  suffix_le h.mem d.mem ((i.ord.mem_succ_iff d.ord).2 le) r

def ledgerMax (z : NatObj V) : NatObj V := keyMax z

theorem support_le {x z : NatObj V}
    (small : ∀ y : NatObj V, Bit x.val y.val → y ≤ z) : x ≤ ledgerMax z := by
  apply (ledgerMax z).ord.1
  apply (below_pow (succ_mem_omega z.mem) _ x.mem).2
  intro i hi b
  exact ((isOrd_of_mem_omega hi).mem_succ_iff z.ord).2 (small ⟨i,hi⟩ b)

def saveMax (n d c h : NatObj V) :=
  ledgerMax (link d (link (keyMax c) (link (keyMax c) (link (keyMax n) (suffixMax h d)))))

theorem Saves.bound {c : NatObj V} (e : Saves n.val d.val c.val h.val A.val t S) :
    A ≤ saveMax n d c h := by
  apply support_le
  intro y b
  obtain ⟨_,_,f,hf,g,hg,v,hv,l,hl,_,_,_,_,x,_,_,code⟩ := e _ y.mem b
  let j : NatObj V := ⟨l,mem_omega_subset d.mem _ hl⟩
  have le : j ≤ d := d.ord.1 _ hl
  have eq : y = link j (link (prefixKey ⟨f,hf⟩ c) (link (prefixKey ⟨g,hg⟩ c)
      (link (prefixKey ⟨v,hv⟩ n) (FullSuffix j h x)))) := NatObj.ext code
  rw [eq]
  exact link_le le (link_le (key_le ⟨f,hf⟩ c) (link_le (key_le ⟨g,hg⟩ c)
    (link_le (key_le ⟨v,hv⟩ n) (full_le le h x))))

theorem Saves.lookup {U : Uniform.Spec (NatObj V)} {Z : NatObj V}
    (e : Saves U.N.val U.D.val U.cap.val h.val A.val t S) (cap : U.cap = capacity U.N U.D)
    (hit : Uniform.saved (binary V) U A p a w i Z) :
    ∃ j, j ∈ t ∧ ∃ s σ P m r, Position U.N.val U.D.val p.val a.val w.val i.val s σ P m r ∧
      app S j = job s P i.val m r ∧ Z = FullSuffix i h r := by
  let z := link i (link (prefixKey p U.cap) (link (prefixKey a U.cap) (link (prefixKey w U.N) Z)))
  obtain ⟨j,hj,f,hf,g,hg,v,hv,l,hl,u,τ,Q,k,x,ok,atj,code⟩ :=
    e _ z.mem ((digit_true A z).1 hit)
  let b : NatObj V := ⟨l,mem_omega_subset U.D.mem _ hl⟩
  have eq : (probe V).pair b ((probe V).pair (prefixKey ⟨f,hf⟩ U.cap)
      ((probe V).pair (prefixKey ⟨g,hg⟩ U.cap)
        ((probe V).pair (prefixKey ⟨v,hv⟩ U.N) (FullSuffix b h x)))) = z :=
    NatObj.ext code.symm
  unfold z link at eq
  rw [addr_inj,addr_inj,addr_inj,addr_inj] at eq
  obtain ⟨rfl,ef,eg,ev,ez⟩ := eq
  rw [cap] at ef eg
  obtain ⟨desc,hm,depth,state,pub⟩ := ok
  refine ⟨j,hj,u,τ,Q,k,x,⟨Describes.alias desc ef eg,hm,depth,state,?_⟩,atj,ez.symm⟩
  unfold Visible at pub ⊢
  rwa [← key_word ev]

theorem Position.push_word (e : Position n.val d.val p.val a.val w.val i.val s σ P (succ m) r)
    (hm : m ∈ (omega : V)) (x : NatObj V) :
    Position n.val d.val p.val a.val w.val (succ i.val) s σ P m (push r (word n.val x.val)) := by
  obtain ⟨desc,_,depth,state,pub⟩ := e
  refine ⟨desc,hm,?_,push_mem i.mem state (mem_power.2 fun _ t =>
    mem_omega_subset n.mem _ (mem_power.1 (word_mem _ _) _ t)),public_push i.mem pub _⟩
  rwa [succ_addN hm,← addN_succ]

end
end ReplaySteel.Internal.Numerals
