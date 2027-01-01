module
public import ReplaySteel.Capacity

@[expose] public section
/-! Extending the numerical ledger and checking earlier rows. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V]

theorem insert_digit (x i : NatObj V) :
    ∃ y, Format.old (probe V) x y ∧ ∀ j, (probe V).digit y j = true ↔
      (probe V).digit x j = true ∨ j = i := by
  let B := succ (addN x.val i.val)
  have hb : B ∈ (omega : V) := succ_mem_omega (addN_mem x.mem i.mem)
  obtain ⟨y,hy,read⟩ := encode hb (sep B fun j => Bit x.val j ∨ j = i.val)
    (mem_power.2 fun _ h => by rw [mem_sep] at h; exact h.1)
  have e (j : NatObj V) : digitN ⟨y,hy⟩ j = true ↔ digitN x j = true ∨ j = i := by
    rw [digit_true,digit_true,read _ j.mem,mem_sep]
    constructor
    · exact fun h => h.2.imp_right NatObj.ext
    rintro (b|rfl)
    · exact ⟨mem_succ.2 (.inl (subset_addN _ _ _ (bit_lt j.mem _ x.mem b))),.inl b⟩
    refine ⟨(j.ord.mem_succ_iff (isOrd_of_mem_omega (addN_mem x.mem j.mem))).2 ?_,.inr rfl⟩
    rw [add_comm x.mem j.mem]
    exact subset_addN _ _
  exact ⟨⟨_,hy⟩,fun j h => (e j).2 (.inl h),e⟩

theorem addr_inj (a b c d : NatObj V) :
    (probe V).pair a b = (probe V).pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    obtain ⟨e,f⟩ := pair_inj a.mem b.mem c.mem d.mem (congrArg NatObj.val h)
    exact ⟨NatObj.ext e,NatObj.ext f⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem insert_ticket (F : Format (binary V)) (book p a : NatObj V) :
    ∃ b, Format.old (probe V) book b ∧ F.ticket b p a ∧ ∀ q c, F.ticket b q c →
      F.ticket book q c ∨
        (prefixKey p F.cap = prefixKey q F.cap ∧ prefixKey a F.cap = prefixKey c F.cap) := by
  obtain ⟨b,old,read⟩ := insert_digit book ((probe V).pair (prefixKey p F.cap) (prefixKey a F.cap))
  refine ⟨b,old,(read _).2 (.inr rfl),fun q c h => ?_⟩
  rcases (read ((probe V).pair (prefixKey q F.cap) (prefixKey c F.cap))).1 h with e|e
  · exact .inl e
  exact .inr ((addr_inj _ _ _ _).1 e.symm)

def Rows (F : Format (binary V)) (rows : NatObj V) (R l : V) : Prop :=
  ∀ a u, F.row rows a u → ∃ i, i ∈ l ∧
    (pfst (app R i) = ∅ ↔ (probe V).digit a zero = true) ∧
    psnd (app R i) = word F.N.val u.val

theorem rows_zero (F : Format (binary V)) : Rows F zero ∅ ∅ := by
  intro a u h
  exact (Bool.false_ne_true (((binary V).zero _).symm.trans h)).elim

theorem Rows.insert {F : Format (binary V)} {rows : NatObj V} {R l : V}
    (h : Rows F rows R l) (a u : NatObj V) {s : V} (side : (probe V).digit a zero = true ↔ s = ∅) :
    ∃ r, Format.old (probe V) rows r ∧ F.row r a u ∧
      Rows F r (put R l (opair s (word F.N.val u.val))) (succ l) := by
  obtain ⟨r,prior,read⟩ := insert_digit rows ((probe V).pair
    (prefixKey a (next zero)) (prefixKey u F.N))
  refine ⟨r,prior,(read _).2 (.inr rfl),fun b v hv => ?_⟩
  rcases (read ((probe V).pair (prefixKey b (next zero)) (prefixKey v F.N))).1 hv with e|e
  · obtain ⟨i,hi,w⟩ := h b v e
    refine ⟨i,mem_succ.2 (.inl hi),?_⟩
    rwa [old hi]
  obtain ⟨ea,eu⟩ := (addr_inj _ _ _ _).1 e
  have same := low_eq ea zero (show zero < next (zero (V := V)) from mem_succ.2 (.inr rfl))
  have words := (key_inj F.N.mem F.N.mem (word_mem _ v.val) (word_mem _ u.val)
    (congrArg NatObj.val eu)).2
  refine ⟨l,mem_succ.2 (.inr rfl),?_⟩
  rw [last,pfst_opair,psnd_opair,same,words]
  exact ⟨side.symm,rfl⟩

theorem Rows.inspect {F : Format (binary V)} {rec' : Record (NatObj V)} {R l : V}
    (h : Rows F rec'.rows R l) (c : NatObj V) (e : Inspect F.N.val R l rec'.time.val c.val) :
    F.inspect rec' c := by
  refine ⟨e.2.1,e.2.2.1,?_⟩
  intro a u row
  obtain ⟨i,hi,side,out⟩ := h a u row
  change Replay.Lower.Flash (probe V).digit u rec'.time c ↔ (probe V).digit a zero = true
  rw [← side,← e.2.2.2 i hi,out]
  constructor
  · rintro ⟨j,le,lt,b⟩
    exact ⟨j.val,lt,(j.ord.not_mem_iff rec'.time.ord).2 le,by
      rw [word,mem_sep]; exact ⟨e.2.2.1 _ lt,(digit_true _ _).1 b⟩⟩
  rintro ⟨j,lt,ne,b⟩
  rw [word,mem_sep] at b
  have oj := mem_omega_subset c.mem _ lt
  exact ⟨⟨j,oj⟩,((isOrd_of_mem_omega oj).not_mem_iff rec'.time.ord).1 ne,lt,
    (digit_true _ _).2 b.2⟩

end
end ReplaySteel.Internal.Numerals

namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V]

/-- An opening book whose every numerical ticket, including any alias at
the capacity bound, gives the same output test and a correct policy. -/
def BookOpening (k n G : NatObj V) : Prop :=
  let F := Format.mk (B := binary V) n (capacity n k) 0
  ∃ (p a b : NatObj V) (s σ : V), Relay.sectionCode (binary V) n G zero p ∧
    F.ticket b p a ∧ Legal n.val s σ ∧
    ∀ q c, F.ticket b q c → PolicyCode n s σ c ∧
      (∀ u r, OutputDigits k n q u r ↔ OutputDigits k n p u r) ∧
      ∀ w v : NatObj V, (∀ j, j < n → (probe V).digit v j =
        (binary V).move ((probe V).digit c zero) c w j) →
        let P := app (game k n G) (word n.val zero.val)
        let B := put ∅ ∅ (ticket n.val k.val s σ P)
        WinsTail n.val k.val (game k n G) (ctx k.val k.val ∅ B ∅ ∅ ∅)
          (job s P ∅ k.val (publicPair s (word n.val v.val) (word n.val w.val)))

theorem book_opening {k n G : NatObj V} (h : OpeningNumbers k n G) : BookOpening k n G := by
  obtain ⟨p,a,s,σ,hp,l,ha,play⟩ := h
  obtain ⟨b,_,ticket,read⟩ := insert_ticket (Format.mk (B := binary V) n (capacity n k) 0) zero p a
  refine ⟨p,a,b,s,σ,(section_formula _ _ _ _).1 hp,ticket,l,?_⟩
  intro q c t
  rcases read q c t with old|⟨eq,e⟩
  · exact (Bool.false_ne_true (((binary V).zero _).symm.trans old)).elim
  have hc := policy_congr (d := k) ha e
  refine ⟨hc,output_congr eq.symm,?_⟩
  intro w v hv
  apply play
  intro j hj
  exact (hv j hj).trans (Bool.eq_iff_iff.mpr ((hc.2 w j hj).trans (ha.2 w j hj).symm))

theorem board_numbers (k n : NatObj V) (hk : zero < k) (lt : k < n)
    (win : BoardWin k.val k.val n.val) :
    ∃ h L J H, Tables h ⟨n,capacity n k,k,L,J,H⟩ ∧
      Uniform.closed (binary V) ⟨n,capacity n k,k,L,J,H⟩ ∧ ∀ G, BookOpening k n G := by
  obtain ⟨h,L,J,H,_,t⟩ := uniform_tables n k (lt_trans hk lt)
  exact ⟨h,L,J,H,(t _).1,(t _).2,fun G => book_opening (opening_numbers k n G hk win)⟩

theorem book_horizons {f : V} (hf : WoodinSequence f) (k : NatObj V) (hk : zero < k) :
    ∃ n : NatObj V, k < n ∧ ∃ h L J H, Tables h ⟨n,capacity n k,k,L,J,H⟩ ∧
      Uniform.closed (binary V) ⟨n,capacity n k,k,L,J,H⟩ ∧ ∀ G, BookOpening k n G := by
  obtain ⟨n,hn,lt,h⟩ := board_horizons hf k.mem k.mem
  exact ⟨⟨n,hn⟩,lt,board_numbers k _ hk lt h⟩

end
end ReplaySteel.Internal.Numerals
