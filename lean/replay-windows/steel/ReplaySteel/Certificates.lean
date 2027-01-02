module
public import ReplaySteel.RecordHistory

@[expose] public section
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
open Classical
variable {V : Type} [L.Structure V] [IsZFC V]
set_option maxHeartbeats 2000000

/-- Only the address is bounded. Witnesses in the set universe can be arbitrary. -/
theorem bounded_bits (z : NatObj V) (D : V → Prop)
    (definable : DP fun x : Fin 1 → V => D (x 0))
    (small : ∀ y : NatObj V, D y.val → y ≤ z) :
    ∃ b : NatObj V, ∀ y : NatObj V, (probe V).digit b y = true ↔ D y.val := by
  obtain ⟨b,hb,read⟩ := encode (succ_mem_omega z.mem) (sep (succ z.val) D)
    (mem_power.2 fun _ h => by rw [mem_sep definable] at h; exact h.1)
  refine ⟨⟨b,hb⟩,fun y => ?_⟩
  rw [show (probe V).digit = digitN from rfl,digit_true,read _ y.mem,mem_sep definable]
  exact and_iff_right_of_imp fun e => (y.ord.mem_succ_iff z.ord).2 (small y e)

def Live (n d c h F k u l B R p a w i Z A : V) : Prop :=
  i ⊆ d ∧ ∃ t S s σ P m r,
    Saves n d c h A t S ∧ Position n d p a w i s σ P m r ∧ Z = suffix i h r ∅ ∧
    WinsTail n d F (ctx (succ k) u l B t S R) (job s P i m r)

@[defn] theorem dpLive {M : ℕ} {n d c h F k u l B R p a w i Z A : (Fin M → V) → V}
    (hn : DT n) (hd : DT d) (hc : DT c) (hh : DT h) (hF : DT F) (hk : DT k) (hu : DT u) (hl : DT l) (hB : DT B) (hR : DT R) (hp : DT p) (ha : DT a) (hw : DT w) (hi : DT i) (hZ : DT Z) (hA : DT A) :
    DP fun e => Live (n e) (d e) (c e) (h e) (F e) (k e) (u e) (l e) (B e) (R e) (p e) (a e) (w e) (i e) (Z e) (A e) := by
  unfold Live WinsTail
  prove_def

def Ready (n d c h F k u b A y : V) : Prop :=
  k ⊆ d ∧ u ⊆ n ∧ ∃ l B t S R,
    Books n d c b (succ l) B ∧ Saves n d c h A t S ∧ RowLog n y l R ∧
    ReplaySteel.Internal.Finite.Wins n d F (ctx k u l B t S R)

@[defn] theorem dpReady {M : ℕ} {n d c h F k u b A y : (Fin M → V) → V}
    (hn : DT n) (hd : DT d) (hc : DT c) (hh : DT h) (hF : DT F) (hk : DT k) (hu : DT u) (hb : DT b) (hA : DT A) (hy : DT y) :
    DP fun e => Ready (n e) (d e) (c e) (h e) (F e) (k e) (u e) (b e) (A e) (y e) := by
  unfold Ready ReplaySteel.Internal.Finite.Wins
  prove_def
variable (U : Uniform.Spec (NatObj V)) (h G : NatObj V)

def LiveAt (k u : NatObj V) (l B R : V) (p a w i Z A : NatObj V) :=
  Live U.N.val U.D.val U.cap.val h.val (game U.D U.N G) k.val u.val l B R
    p.val a.val w.val i.val Z.val A.val

def ReadyAt (k : NatObj V) (s : Record (NatObj V)) :=
  Ready U.N.val U.D.val U.cap.val h.val (game U.D U.N G) k.val s.time.val
    s.book.val s.saves.val s.rows.val

def NodeTable (k u : NatObj V) (l B R : V) (p a w C : NatObj V) :=
  ∀ i Z A, Uniform.node (probe V) C i Z A ↔ LiveAt U h G k u l B R p a w i Z A

def MarkTable (M : NatObj V) :=
  ∀ k s, (fmt U.N U.cap).marked M k s ↔ ReadyAt U h G k s

theorem node_table (k u : NatObj V) (l B R : V) (p a w : NatObj V) :
    ∃ C, NodeTable U h G k u l B R p a w C := by
  let D := fun z : V => ∃ i, i ∈ (omega : V) ∧ ∃ Z, Z ∈ (omega : V) ∧ ∃ A, A ∈ (omega : V) ∧
    Live U.N.val U.D.val U.cap.val h.val (game U.D U.N G) k.val u.val l B R
      p.val a.val w.val i Z A ∧ z = pair i (pair Z (pair A ∅))
  let maxAddr := link U.D (link (suffixMax h U.D) (link (saveMax U.N U.D U.cap h) zero))
  have small : ∀ y : NatObj V, D y.val → y ≤ maxAddr := by
    rintro y ⟨i,hi,Z,hZ,A,hA,⟨le,t,S,_,_,_,_,r,e,_,rfl,_⟩,eq⟩
    have bound : (⟨A,hA⟩ : NatObj V) ≤ saveMax U.N U.D U.cap h := Saves.bound e
    have il : (⟨i,hi⟩ : NatObj V) ≤ U.D := le
    rw [show y = link ⟨i,hi⟩ (link (FullSuffix ⟨i,hi⟩ h r) (link ⟨A,hA⟩ zero)) from NatObj.ext eq]
    exact link_le il (link_le (full_le il h r) (link_le bound (le_refl zero)))
  obtain ⟨C,read⟩ := bounded_bits maxAddr D (by unfold D; prove_def) small
  refine ⟨C,fun i Z A => (read (link i (link Z (link A zero)))).trans ?_⟩
  constructor
  · rintro ⟨j,hj,Y,hY,T,hT,live,eq⟩
    have same : link i (link Z (link A zero)) = link ⟨j,hj⟩ (link ⟨Y,hY⟩ (link ⟨T,hT⟩ zero)) :=
      NatObj.ext eq
    unfold link at same
    rw [addr_inj,addr_inj,addr_inj] at same
    obtain ⟨rfl,rfl,rfl,_⟩ := same
    exact live
  exact fun live => ⟨_,i.mem,_,Z.mem,_,A.mem,live,rfl⟩

theorem mark_table : ∃ M, MarkTable U h G M := by
  let D := fun z : V => ∃ k, k ∈ (omega : V) ∧ ∃ u, u ∈ (omega : V) ∧
    ∃ b, b ∈ (omega : V) ∧ ∃ A, A ∈ (omega : V) ∧ ∃ y, y ∈ (omega : V) ∧
      Ready U.N.val U.D.val U.cap.val h.val (game U.D U.N G) k u b A y ∧
      z = pair U.N.val (pair U.cap.val (pair k (pair u (pair b (pair A (pair y ∅))))))
  let tag := fun k u b A y => link U.N (link U.cap (link k (link u (link b (link A (link y zero))))))
  let maxAddr := tag U.D U.N (bookMax U.cap) (saveMax U.N U.D U.cap h) (rowMax U.N)
  have small : ∀ z : NatObj V, D z.val → z ≤ maxAddr := by
    rintro z ⟨k,hk,u,hu,b,hb,A,hA,y,hy,⟨dk,nu,l,B,t,S,R,book,saves,rows,_⟩,eq⟩
    have bb := Books.bound (n := U.N) (d := U.D) (c := U.cap) (b := ⟨b,hb⟩) book
    have ba := Saves.bound (n := U.N) (d := U.D) (c := U.cap) (h := h) (A := ⟨A,hA⟩) saves
    have by' := RowLog.bound (n := U.N) (b := ⟨y,hy⟩) rows
    have il : (⟨k,hk⟩ : NatObj V) ≤ U.D := dk
    have ul : (⟨u,hu⟩ : NatObj V) ≤ U.N := nu
    rw [show z = tag ⟨k,hk⟩ ⟨u,hu⟩ ⟨b,hb⟩ ⟨A,hA⟩ ⟨y,hy⟩ from NatObj.ext eq]
    exact link_le (le_refl U.N) (link_le (le_refl U.cap) (link_le il (link_le ul
      (link_le bb (link_le ba (link_le by' (le_refl zero)))))))
  obtain ⟨M,read⟩ := bounded_bits maxAddr D (by unfold D; prove_def) small
  refine ⟨M,fun k s => (read (tag k s.time s.book s.saves s.rows)).trans ?_⟩
  constructor
  · rintro ⟨j,hj,u,hu,b,hb,A,hA,y,hy,ready,eq⟩
    have same : tag k s.time s.book s.saves s.rows =
        tag ⟨j,hj⟩ ⟨u,hu⟩ ⟨b,hb⟩ ⟨A,hA⟩ ⟨y,hy⟩ := NatObj.ext eq
    unfold tag link at same
    rw [addr_inj,addr_inj,addr_inj,addr_inj,addr_inj,addr_inj,addr_inj] at same
    rcases s with ⟨time,book,saves,rows⟩
    dsimp only at same
    obtain ⟨_,_,rfl,rfl,rfl,rfl,rfl,_⟩ := same
    exact ready
  exact fun ready => ⟨_,k.mem,_,s.time.mem,_,s.book.mem,_,s.saves.mem,_,s.rows.mem,ready,rfl⟩

end
end ReplaySteel.Internal.Numerals
