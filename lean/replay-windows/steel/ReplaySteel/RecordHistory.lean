module
public import ReplaySteel.SaveHistory

@[expose] public section
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
open Classical
variable {V : Type} [L.Structure V] [IsZFC V]
set_option maxHeartbeats 2000000

def Books (n d c b L B : V) : Prop :=
  ∀ z, z ∈ (omega : V) → Bit b z →
    ∃ j, j ∈ L ∧ ∃ p, p ∈ (omega : V) ∧ ∃ a, a ∈ (omega : V) ∧
      ∃ s σ P, Describes n d p a s σ P ∧ app B j = ticket n d s σ P ∧
        z = pair (key c (word c p)) (key c (word c a))

@[defn] theorem dpBooks {M : ℕ} {n d c b L B : (Fin M → V) → V}
    (hn : DT n) (hd : DT d) (hc : DT c) (hb : DT b) (hL : DT L) (hB : DT B) :
    DP fun e => Books (n e) (d e) (c e) (b e) (L e) (B e) := by
  unfold Books
  prove_def

def RowLog (n b l R : V) : Prop :=
  ∀ z, z ∈ (omega : V) → Bit b z →
    ∃ j, j ∈ l ∧ ∃ a, a ∈ (omega : V) ∧ ∃ u, u ∈ (omega : V) ∧
      (pfst (app R j) = ∅ ↔ Bit a ∅) ∧ psnd (app R j) = word n u ∧
      z = pair (key (succ ∅) (word (succ ∅) a)) (key n (word n u))

@[defn] theorem dpRowLog {M : ℕ} {n b l R : (Fin M → V) → V}
    (hn : DT n) (hb : DT b) (hl : DT l) (hR : DT R) :
    DP fun e => RowLog (n e) (b e) (l e) (R e) := by
  unfold RowLog
  prove_def
variable {n d c b p a w : NatObj V} {s σ P l B R : V}

def fmt (n c : NatObj V) := Format.mk (B := binary V) n c 0

theorem books_empty (n d c : V) : Books n d c ∅ ∅ ∅ :=
  fun _ hz bit => (zero_bit hz bit).elim

theorem Books.insert (e : Books n.val d.val c.val b.val l B)
    (desc : Describes n.val d.val p.val a.val s σ P) :
    ∃ y, Format.old (probe V) b y ∧ (fmt n c).ticket y p a ∧
      Books n.val d.val c.val y.val (succ l) (put B l (ticket n.val d.val s σ P)) := by
  let z := link (prefixKey p c) (prefixKey a c)
  obtain ⟨y,prior,read⟩ := insert_digit b z
  refine ⟨y,prior,(read z).2 (.inr rfl),fun x hx bit => ?_⟩
  rcases (read ⟨x,hx⟩).1 ((digit_true _ _).2 bit) with prev|eq
  · obtain ⟨j,hj,f,hf,g,hg,u,τ,Q,ok,atj,code⟩ := e x hx ((digit_true _ _).1 prev)
    exact ⟨j,mem_succ.2 (.inl hj),f,hf,g,hg,u,τ,Q,ok,by rw [old hj,atj],code⟩
  exact ⟨l,mem_succ.2 (.inr rfl),_,p.mem,_,a.mem,s,σ,P,desc,last _ _ _,congrArg NatObj.val eq⟩

def bookMax (c : NatObj V) := ledgerMax (link (keyMax c) (keyMax c))

theorem Books.bound (e : Books n.val d.val c.val b.val l B) : b ≤ bookMax c := by
  apply support_le
  intro y bit
  obtain ⟨_,_,f,hf,g,hg,_,_,_,_,_,code⟩ := e _ y.mem bit
  rw [show y = link (prefixKey ⟨f,hf⟩ c) (prefixKey ⟨g,hg⟩ c) from NatObj.ext code]
  exact link_le (key_le ⟨f,hf⟩ c) (key_le ⟨g,hg⟩ c)

theorem Books.lookup (e : Books n.val d.val c.val b.val l B) (cap : c = capacity n d)
    (hit : (fmt n c).ticket b p a) :
    ∃ j, j ∈ l ∧ ∃ s σ P, Describes n.val d.val p.val a.val s σ P ∧
      app B j = ticket n.val d.val s σ P := by
  let z := link (prefixKey p c) (prefixKey a c)
  obtain ⟨j,hj,f,hf,g,hg,u,τ,Q,ok,atj,code⟩ := e _ z.mem ((digit_true b z).1 hit)
  have eq : link (prefixKey ⟨f,hf⟩ c) (prefixKey ⟨g,hg⟩ c) = z := NatObj.ext code.symm
  obtain ⟨ep,ea⟩ := (addr_inj _ _ _ _).1 eq
  rw [cap] at ep ea
  exact ⟨j,hj,u,τ,Q,Describes.alias ok ep ea,atj⟩

theorem log_empty (n : V) : RowLog n ∅ ∅ ∅ :=
  fun _ hz bit => (zero_bit hz bit).elim

theorem RowLog.insert (e : RowLog n.val b.val l R) (c w : NatObj V)
    (side : (probe V).digit a zero = true ↔ s = ∅) :
    ∃ y, Format.old (probe V) b y ∧ (fmt n c).row y a w ∧
      RowLog n.val y.val (succ l) (put R l (opair s (word n.val w.val))) := by
  let z := link (prefixKey a (next zero)) (prefixKey w n)
  obtain ⟨y,prior,read⟩ := insert_digit b z
  refine ⟨y,prior,(read z).2 (.inr rfl),fun x hx bit => ?_⟩
  rcases (read ⟨x,hx⟩).1 ((digit_true _ _).2 bit) with prev|eq
  · obtain ⟨j,hj,f,hf,g,hg,ok,out,code⟩ := e x hx ((digit_true _ _).1 prev)
    refine ⟨j,mem_succ.2 (.inl hj),f,hf,g,hg,?_⟩
    rw [old hj]
    exact ⟨ok,out,code⟩
  refine ⟨l,mem_succ.2 (.inr rfl),_,a.mem,_,w.mem,?_⟩
  rw [last,pfst_opair,psnd_opair]
  exact ⟨side.symm.trans (digit_true a zero),rfl,congrArg NatObj.val eq⟩

def rowMax (n : NatObj V) := ledgerMax (link (keyMax (next zero)) (keyMax n))

theorem RowLog.bound (e : RowLog n.val b.val l R) : b ≤ rowMax n := by
  apply support_le
  intro y bit
  obtain ⟨_,_,f,hf,g,hg,_,_,code⟩ := e _ y.mem bit
  rw [show y = link (prefixKey ⟨f,hf⟩ (next zero)) (prefixKey ⟨g,hg⟩ n) from NatObj.ext code]
  exact link_le (key_le ⟨f,hf⟩ (next zero)) (key_le ⟨g,hg⟩ n)

theorem RowLog.rows (e : RowLog n.val b.val l R) (c : NatObj V) : Rows (fmt n c) b R l := by
  intro a w hit
  let z := link (prefixKey a (next zero)) (prefixKey w n)
  obtain ⟨j,hj,f,hf,g,hg,ok,out,code⟩ := e _ z.mem ((digit_true b z).1 hit)
  have eq : link (prefixKey ⟨f,hf⟩ (next zero)) (prefixKey ⟨g,hg⟩ n) = z :=
    NatObj.ext code.symm
  obtain ⟨ea,ew⟩ := (addr_inj _ _ _ _).1 eq
  have same := low_eq ea zero (show zero < next (zero (V := V)) from mem_succ.2 (.inr rfl))
  refine ⟨j,hj,?_,out.trans (key_word ew)⟩
  change digitN ⟨f,hf⟩ zero = digitN a zero at same
  change _ ↔ digitN a zero = true
  rw [← same,digit_true]
  exact ok

end
end ReplaySteel.Internal.Numerals
