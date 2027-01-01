module
public import Replay.Game

@[expose] public section

/-! The four-round clock in the registration game. No determinacy input. -/
set_option autoImplicit false
namespace Replay

variable {W : Type}

/-- Follow any pending tail, keeping the actual output and saved boundaries. -/
theorem Tail.finish [Nonempty W] {k : ℕ} {J : Job W} {S : List (Job W)} {K : Post W}
    (h : Tail k J S K) :
    ∃ zs S', S ⊆ S' ∧ K ⟨J.side,J.out zs⟩ S' := by
  induction k generalizing J S with
  | zero => exact ⟨[],S,List.Subset.refl _,h⟩
  | succ k ih =>
    rw [Tail] at h
    have step : ∃ z, Tail k (J.next z) (J :: S) K := by
      split at h
      · exact h
      · exact ⟨Classical.arbitrary W,h _⟩
    obtain ⟨z,hz⟩ := step
    obtain ⟨zs,S',hs,hk⟩ := ih hz
    exact ⟨z :: zs,S',fun {_} hx => hs (List.mem_cons_of_mem J hx),hk⟩

variable {d n k m : ℕ} {B : List (Ticket (Word n))} {S : List (Job (Word n))}
    {R : List (Row (Word n))}

def After (d k m : ℕ) (B : List (Ticket (Word n))) (R : List (Row (Word n))) :
    Post (Word n) := fun r S' => ∃ b, Check R m b ∧ Win d k b B S' (r :: R)

theorem Win.step (h : Win d (k+1) m B S R) :
    ∃ b B' S' r, Check R m b ∧ Win d k b B' S' (r :: R) := by
  rw [Win] at h
  obtain ⟨p,hp⟩ := h (blank d n)
  obtain ⟨zs,S',_,b,hb,hw⟩ :=
    (hp.1 _ List.mem_cons_self (zero n)).finish
  exact ⟨b,_,S',_,hb,hw⟩

theorem Win.room (h : Win d k m B S R) (hm : m ≤ n) : m + k ≤ n := by
  induction k generalizing m B S R with
  | zero => exact hm
  | succ k ih =>
    obtain ⟨b,_,_,_,⟨hlt,hb,_⟩,hw⟩ := h.step
    have := ih hw hb
    omega

theorem q_room (h : q d k n) (hk : k ≤ n) : 2*k ≤ n := by
  have := Win.room h hk
  omega

theorem q_one (d : ℕ) : q d 1 2 := by
  rw [q, Win]
  intro P
  refine ⟨idle 2, ?_⟩
  have ht (k : ℕ) (J : Job (Word 2)) (S : List (Job (Word 2))) :
      Tail k J S (After d 0 1 [register P (idle 2)] []) := by
    induction k generalizing J S with
    | zero => exact ⟨2,⟨by decide,le_rfl,by simp⟩,trivial⟩
    | succ k ih =>
      rw [Tail]
      split
      · exact ⟨zero _,ih _ _⟩
      · exact fun z => ih _ _
  exact ⟨fun _ _ _ => ht _ _ _,by simp⟩

/-- A persistent registration imposes constraints on *pairs* of outcomes
in two consecutive common windows. The second registration is a dummy. -/
theorem pair_checks {f : Ticket (Word n)}
    (hp : Play (f :: B) S (After d (k+3) m (f :: B) R)) (u v : Word n) :
    ∃ (xs ys : List (Word n)) (a b c : ℕ),
      m < a ∧ Check [⟨(f u).side,(f u).out xs⟩,⟨(f v).side,(f v).out ys⟩] a b ∧
        Check [⟨(f u).side,(f u).out xs⟩,⟨(f v).side,(f v).out ys⟩] b c := by
  obtain ⟨xs,_,_,b₁,h₁,hw⟩ := (hp.1 f List.mem_cons_self u).finish
  rw [Win] at hw
  obtain ⟨p,hp'⟩ := hw (blank d n)
  obtain ⟨ys,_,_,a,h₂,hw'⟩ :=
    (hp'.1 f (List.mem_cons_of_mem _ List.mem_cons_self) v).finish
  obtain ⟨b,_,_,_,h₃,hw''⟩ := hw'.step
  obtain ⟨c,_,_,_,h₄,_⟩ := hw''.step
  refine ⟨xs,ys,a,b,c,Nat.lt_trans h₁.1 h₂.1,
    ⟨h₃.1,h₃.2.1,?_⟩,⟨h₄.1,h₄.2.1,?_⟩⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
    have h := List.forall_mem_cons.mp h₃.2.2
    exact ⟨(List.forall_mem_cons.mp h.2).1,h.1⟩
  · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, implies_true, and_true]
    have h := List.forall_mem_cons.mp (List.forall_mem_cons.mp h₄.2.2).2
    exact ⟨(List.forall_mem_cons.mp h.2).1,h.1⟩

namespace Clock

/-- Little endian, including leading zeros. -/
def digits (l i : ℕ) : Word l := fun j => i.testBit j.val

theorem digits_inj (m : ℕ) :
    Function.Injective (fun i : Fin (2^m) => digits m i.val) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  have hi := Nat.testBit_mod_two_pow i.val m t
  have hj := Nat.testBit_mod_two_pow j.val m t
  rw [Nat.mod_eq_of_lt i.isLt] at hi
  rw [Nat.mod_eq_of_lt j.isLt] at hj
  by_cases ht : t < m
  · exact congrFun h ⟨t,ht⟩
  · simp [ht] at hi hj
    exact hi.trans hj.symm

noncomputable def value (w : Word m) : ℕ :=
  letI : Nonempty (Fin (2^m)) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  (Function.invFun (fun i : Fin (2^m) => digits m i.val) w).val

theorem decode {i : ℕ} (hi : i < 2^m) : value (digits m i) = i := by
  let : Nonempty (Fin (2^m)) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  exact congrArg Fin.val (Function.leftInverse_invFun (digits_inj m) ⟨i,hi⟩)

/-- Index j is physical time j+1. The threshold is reached at time i. -/
noncomputable def clock (d n m : ℕ) : Table d n := fun j x y _ =>
  if h : m ≤ j.val then
    x ⟨m,by omega⟩ == decide (value (trunc y m (by omega)) ≤ j.val+1)
  else false

theorem flash (x y : Word n) (zs : List (Word n)) (j : Fin n) (hm : m ≤ j.val) :
    output (clock d n m) x y zs j = true ↔
      x ⟨m,by omega⟩ = decide (value (trunc y m (by omega)) ≤ j.val+1) := by
  simp [output, clock, hm, trunc]
  rfl

theorem at_A {p : Policy n} (ha : p.side = true)
    (zs : List (Word n)) (j : Fin n) (hm : m ≤ j.val) {i : ℕ} (hi : i < 2^m) :
    (register (clock d n m) p (digits n i)).out zs j = true ↔
      p.reply (digits n i) ⟨m,by omega⟩ = decide (i ≤ j.val+1) := by
  simp only [register,ha,↓reduceIte]
  rw [flash _ _ _ _ hm]
  change (_ = decide (value (digits m i) ≤ j.val+1)) ↔ _
  rw [decode hi]


variable {p : Policy n}

def Accepted (d k m : ℕ) (B : List (Ticket (Word n))) (S : List (Job (Word n)))
    (R : List (Row (Word n))) (p : Policy n) : Prop :=
  let f := register (clock d n m) p
  Play (f :: B) S (After d (k+3) m (f :: B) R)

/-- The common hypothesis used in the registration and feedback clocks. -/
def Paired (d m : ℕ) (p : Policy n) : Prop :=
  let f := register (clock d n m) p
  ∀ u v, ∃ (xs ys : List (Word n)) (a b c : ℕ),
    m < a ∧ Check [⟨(f u).side,(f u).out xs⟩,⟨(f v).side,(f v).out ys⟩] a b ∧
      Check [⟨(f u).side,(f u).out xs⟩,⟨(f v).side,(f v).out ys⟩] b c

theorem pairs (hp : Accepted d k m B S R p) : Paired d m p := pair_checks hp

theorem side_of_pairs (hp : Paired d m p) : p.side = true := by
  by_contra hf
  have hB := Bool.eq_false_iff.mpr hf
  let v : Word n := fun i => decide (i.val = m)
  let f := register (clock d n m) p
  obtain ⟨xs,ys,a,b,_,ha,hb,_⟩ := hp (zero n) v
  have hm : m < n := by have := hb.1; have := hb.2.1; omega
  have eq : trunc (p.reply (zero n)) m hm.le = trunc (p.reply v) m hm.le := by
    funext i
    apply congrArg (p.act ⟨i.val,by omega⟩)
    funext j
    have hj : j.val < i.val+1 := by simpa [obs,hB] using j.isLt
    simp [trunc,v,zero,show j.val ≠ m by omega]
  let j : Fin n := ⟨a,Nat.lt_of_lt_of_le hb.1 hb.2.1⟩
  have h1 := (List.forall_mem_cons.mp hb.2.2).1
  have h2 := (List.forall_mem_cons.mp (List.forall_mem_cons.mp hb.2.2).2).1
  have dark (w : Word n) (zs : List (Word n))
      (h : Hit (f w |>.out zs) a b ↔ (f w).side = true) :
      w ⟨m,hm⟩ ≠ decide (value (trunc (p.reply w) m hm.le) ≤ j.val+1) := by
    intro he
    apply hf
    apply h.mp
    refine ⟨j,le_rfl,hb.1,?_⟩
    simp only [f,register,hB,Bool.false_eq_true,↓reduceIte]
    exact (flash _ _ _ _ ha.le).mpr he
  have h0 := dark _ _ h1
  have h1' := dark _ _ h2
  rw [eq] at h0
  simp only [zero, v, decide_true] at h0 h1'
  cases he : decide (value (trunc (p.reply v) m hm.le) ≤ j.val + 1)
  · exact h0 he.symm
  · exact h1' he.symm

theorem reply_of_pairs (hp : Paired d m p) (hm : m < n)
    (i : ℕ) (hi : i < 2^m) : p.reply (digits n i) ⟨m,hm⟩ = true := by
  have ha := side_of_pairs hp
  induction i with
  | zero =>
    obtain ⟨xs,_,a,b,_,hma,hb,_⟩ :=
      hp (digits n 0) (digits n 0)
    obtain ⟨j,hj,_,hf⟩ := (List.forall_mem_cons.mp hb.2.2).1.mpr ha
    have h := (at_A (d := d) ha xs j (Nat.le_trans hma.le hj) hi).mp hf
    simpa using h
  | succ i ih =>
    have hi' : i < 2^m := by omega
    obtain ⟨xs,ys,a,b,c,hma,hb,hc⟩ :=
      hp (digits n i) (digits n (i+1))
    obtain ⟨j,hj,hjb,hf⟩ := (List.forall_mem_cons.mp hb.2.2).1.mpr ha
    obtain ⟨l,hl,_,hg⟩ :=
      (List.forall_mem_cons.mp (List.forall_mem_cons.mp hc.2.2).2).1.mpr ha
    have h := (at_A (d := d) ha xs j (by omega) hi').mp hf
    rw [ih hi'] at h
    have hij := of_decide_eq_true h.symm
    have h' := (at_A (d := d) ha ys l (by omega) hi).mp hg
    exact h'.trans (decide_eq_true (by omega))

/-- The largest input works for every winning designation, every actual
completion of this play and every subsequent legal inspection. -/
theorem reach_of_pairs (hp : Paired d m p) (xs : List (Word n)) {a b : ℕ}
    (hma : m < a) (hb : Check
      (⟨p.side,(register (clock d n m) p (digits n (2^m-1))).out xs⟩ :: R) a b) :
    2^m-1 ≤ b := by
  have ha := side_of_pairs hp
  obtain ⟨j,hj,hjb,hf⟩ := (List.forall_mem_cons.mp hb.2.2).1.mpr ha
  have hi : 2^m-1 < 2^m := by have := Nat.pow_pos (a := 2) (n := m) (by decide); omega
  have h := (at_A (d := d) ha xs j (by omega) hi).mp hf
  rw [reply_of_pairs hp _ _ hi] at h
  exact Nat.le_trans (of_decide_eq_true h.symm) hjb

theorem forced_side (hp : Accepted d k m B S R p) : p.side = true :=
  side_of_pairs (pairs hp)

theorem forced_reply (hp : Accepted d k m B S R p) (hm : m < n)
    (i : ℕ) (hi : i < 2^m) : p.reply (digits n i) ⟨m,hm⟩ = true :=
  reply_of_pairs (pairs hp) hm i hi

theorem reach (hp : Accepted d k m B S R p) (xs : List (Word n)) {a b : ℕ}
    (hma : m < a) (hb : Check
      (⟨p.side,(register (clock d n m) p (digits n (2^m-1))).out xs⟩ :: R) a b) :
    2^m-1 ≤ b := reach_of_pairs (pairs hp) xs hma hb

end Clock

/-- Four rounds of remaining budget force a jump in just two rounds.
Both checks are retained, including the newly born row at the second one. -/
theorem Win.jump (hw : Win d (k+4) m B S R) :
    ∃ a b B' S' r s, Check R m a ∧ Check (r :: R) a b ∧ 2^m-1 ≤ b ∧
      Win d (k+2) b B' S' (s :: r :: R) := by
  rw [Win] at hw
  obtain ⟨p,hp⟩ := hw (Clock.clock d n m)
  obtain ⟨xs,_,_,a,h₁,hk⟩ := (hp.1 _ List.mem_cons_self (Clock.digits n (2^m-1))).finish
  obtain ⟨b,B',S',s,h₂,hk'⟩ := hk.step
  exact ⟨a,b,B',S',_,s,h₁,h₂,Clock.reach (p := p) (k := k) hp xs h₁.1 h₂,hk'⟩

def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | s+1, x => tower s (2^x-1)

theorem tower_mono (s : ℕ) {x y : ℕ} (h : x ≤ y) : tower s x ≤ tower s y := by
  induction s generalizing x y with
  | zero => exact h
  | succ s ih => exact ih (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) _)

/-- Includes the two or more terminal rounds which can no longer force jumps. -/
theorem Win.growth (h : Win d k m B S R) (s : ℕ) (hs : 2*s+2 ≤ k) :
    tower s m + (k - 2*s) ≤ n := by
  induction s generalizing k m B S R with
  | zero =>
    have hm : m ≤ n := by
      cases k with
      | zero => omega
      | succ k =>
        obtain ⟨_,_,_,_,hcheck,_⟩ := h.step
        exact Nat.le_trans hcheck.1.le hcheck.2.1
    simpa [tower] using h.room hm
  | succ s ih =>
    obtain ⟨k',rfl⟩ : ∃ l, k = l + 4 := ⟨k-4,by omega⟩
    obtain ⟨_,b,_,_,_,_,_,_,hbig,h'⟩ := h.jump
    have hg := ih h' (by omega)
    have ht := tower_mono s hbig
    rw [tower]
    omega

theorem q_growth (h : q d k n) (hk : 2 ≤ k) :
    let s := (k-2)/2
    tower s k + (k - 2*s) ≤ n :=
  Win.growth h _ (by omega)

end Replay
