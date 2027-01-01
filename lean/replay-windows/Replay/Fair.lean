module
public import Replay.Projection

@[expose] public section

/-! The lower transfer at the level of the game. The number line, words,
table codes and policy codes can be those of a countable nonstandard model.
Only the number of remaining whole-word moves is a standard natural. -/
set_option autoImplicit false
namespace Replay.Lower

variable {T W P A : Type} [LinearOrder T]

/-- Accessible residual plays and completed rows. A finished play can
also be exposed as a leaf. No choice of an external strategy is required. -/
structure View (T W : Type) where
  cut : T
  front : Job W → Prop
  marked : Row W → Prop

def Flash (bit : W → T → Bool) (w : W) (a b : T) : Prop :=
  ∃ j, a ≤ j ∧ j < b ∧ bit w j = true

structure Advance (bit : W → T → Bool) (s t : View T W) : Prop where
  lt : s.cut < t.cut
  front : ∀ J, s.front J → t.front J
  rows : ∀ r, s.marked r → t.marked r
  check : ∀ r, s.marked r → (Flash bit r.word s.cut t.cut ↔ r.side = true)

variable {bit : W → T → Bool} {s t u : View T W}

theorem Advance.trans (h : Advance bit s t) (g : Advance bit t u) : Advance bit s u := by
  refine ⟨lt_trans h.lt g.lt, fun J hJ => g.front J (h.front J hJ),
    fun r hr => g.rows r (h.rows r hr), ?_⟩
  intro r hr
  constructor
  · rintro ⟨j,hs,hu,hj⟩
    rcases lt_or_ge j t.cut with ht|ht
    · exact (h.check r hr).mp ⟨j,hs,ht,hj⟩
    · exact (g.check r (h.rows r hr)).mp ⟨j,ht,hu,hj⟩
  · intro ha
    obtain ⟨j,hs,ht,hj⟩ := (h.check r hr).mpr ha
    exact ⟨j,hs,lt_trans ht g.lt,hj⟩

/-- A public play and its exact already played word prefix. -/
abbrev Address (P A W : Type) := P × A × W × List W
abbrev Request (P A W : Type) := P ⊕ (Address P A W × W)
abbrev Launch (P A W : Type) := P → A → Ticket W

def resume (L : Launch P A W) (a : Address P A W) : Job W :=
  a.2.2.2.foldl Job.next (L a.1 a.2.1 a.2.2.1)

def Respond (J : Job W) (z : W) (t : View T W) : Prop :=
  if J.left = 0 then t.marked J.row
  else if J.turn = J.side then ∃ w, t.front (J.next w)
  else t.front (J.next z)

/-- Service one request if it is already enabled. At a Keeper move one
actual child suffices. The requested word is compulsory at a Challenger move. -/
def Serve (L : Launch P A W) (s : View T W) (q : Request P A W) (t : View T W) : Prop :=
  match q with
  | .inl p => ∃ a, ∀ w, t.front (L p a w)
  | .inr (a,z) => s.front (resume L a) → Respond (resume L a) z t

theorem Serve.later {L : Launch P A W} {q : Request P A W}
    (h : Serve L s q t) (g : Advance bit t u) : Serve L s q u := by
  rcases q with p|⟨a,z⟩
  · obtain ⟨a,ha⟩ := h
    exact ⟨a,fun w => g.front _ (ha w)⟩
  · intro hs
    have ht := h hs
    unfold Respond at ht ⊢
    split
    · exact g.rows _ (by simpa [*] using ht)
    · split
      · simp only [*,↓reduceIte] at ht
        obtain ⟨w,hw⟩ := ht
        exact ⟨w,g.front _ hw⟩
      · exact g.front _ (by simpa [*] using ht)

/-- A local extension property, one request and one growth block. -/
def Extendible (L : Launch P A W) (bit : W → T → Bool) (E : T → T)
    (V : View T W → Prop) : Prop :=
  ∀ s, V s → ∀ q, ∃ t, V t ∧ Advance bit s t ∧ E s.cut ≤ t.cut ∧ Serve L s q t

structure Run (L : Launch P A W) (bit : W → T → Bool) (E : T → T) where
  state : ℕ → View T W
  step : ∀ i, Advance bit (state i) (state (i+1))
  grow : ∀ i, E (state i).cut ≤ (state (i+1)).cut
  fair : ∀ q n, ∃ i, n ≤ i ∧ Serve L (state i) q (state (i+1))

variable {L : Launch P A W} {E : T → T} {V : View T W → Prop}

theorem schedule [Countable P] [Countable A] [Countable W] [Nonempty P]
    (h : Extendible L bit E V) (hs : V s) :
    ∃ r : Run L bit E, r.state 0 = s ∧ ∀ i, V (r.state i) := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat (Request P A W)
  let q := fun i : ℕ => f (Nat.unpair i).1
  have next (i : ℕ) (x : Subtype V) : ∃ y : Subtype V,
      Advance bit x.val y.val ∧ E x.val.cut ≤ y.val.cut ∧ Serve L x.val (q i) y.val := by
    obtain ⟨y,hy,he⟩ := h x.val x.property (q i)
    exact ⟨⟨y,hy⟩,he⟩
  let a : ℕ → Subtype V := Nat.rec ⟨s,hs⟩ fun i x => (next i x).choose
  have step (i : ℕ) : Advance bit (a i).val (a (i+1)).val ∧
      E (a i).val.cut ≤ (a (i+1)).val.cut ∧ Serve L (a i).val (q i) (a (i+1)).val :=
    (next i (a i)).choose_spec
  refine ⟨⟨fun i => (a i).val, fun i => (step i).1, fun i => (step i).2.1, ?_⟩,
    rfl,fun i => (a i).property⟩
  intro req n
  obtain ⟨j,rfl⟩ := hf req
  exact ⟨Nat.pair j n,Nat.right_le_pair j n,by
    simpa [q,Nat.unpair_pair] using (step (Nat.pair j n)).2.2⟩

def Recurrent (I : T → Prop) (bit : W → T → Bool) (w : W) : Prop :=
  ∀ x, I x → ∃ j, I j ∧ x ≤ j ∧ bit w j = true

/-- The public policy must work for every opponent word. The remaining
quantifiers range over the *same* domain for every game. -/
def DeterminedOn (L : Launch P A W) (bit : W → T → Bool) (I : T → Prop) : Prop :=
  ∀ p, ∃ a, ∀ w, let J := L p a w
    Holds J.left J.turn J.side (fun zs => Recurrent I bit (J.out zs))

namespace Run

variable (r : Run L bit E)

def cut (x : T) : Prop := ∃ n, x ≤ (r.state n).cut

theorem increasing : StrictMono fun i => (r.state i).cut :=
  strictMono_nat_of_lt_succ fun i => (r.step i).lt

theorem down {x y : T} (hx : r.cut x) (hy : y ≤ x) : r.cut y := by
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,le_trans hy hi⟩

theorem closed (he : Monotone E) {x : T} (hx : r.cut x) : r.cut (E x) := by
  obtain ⟨i,hi⟩ := hx
  exact ⟨i+1,le_trans (he hi) (r.grow i)⟩

theorem noLast {x : T} (hx : r.cut x) : ∃ y, r.cut y ∧ x < y := by
  obtain ⟨i,hi⟩ := hx
  exact ⟨_,⟨i+1,le_rfl⟩,lt_of_le_of_lt hi (r.step i).lt⟩

theorem advance {i j : ℕ} (h : i < j) : Advance bit (r.state i) (r.state j) := by
  induction j, h using Nat.le_induction with
  | base => exact r.step i
  | succ j _ ih => exact ih.trans (r.step j)

theorem polarity {i : ℕ} {v : Row W} (hv : (r.state i).marked v) :
    Recurrent r.cut bit v.word ↔ v.side = true := by
  constructor
  · intro h
    obtain ⟨j,⟨n,hn⟩,hj,hb⟩ := h _ ⟨i,le_rfl⟩
    have hle : i ≤ n := r.increasing.le_iff_le.mp (le_trans hj hn)
    exact ((r.advance (Nat.lt_succ_of_le hle)).check v hv).mp
      ⟨j,hj,lt_of_le_of_lt hn (r.step n).lt,hb⟩
  · rintro ha x ⟨n,hn⟩
    let l := max n i
    have hvl : (r.state l).marked v := by
      rcases lt_or_eq_of_le (show i ≤ l from le_max_right _ _) with h|h
      · exact (r.advance h).rows _ hv
      · exact h ▸ hv
    obtain ⟨j,hj,hj',hb⟩ := ((r.step l).check _ hvl).mpr ha
    exact ⟨j,⟨l+1,hj'.le⟩,le_trans (le_trans hn
      (r.increasing.monotone (le_max_left n i))) hj,hb⟩

def Seen (J : Job W) := ∃ i, (r.state i).front J

theorem answer (a : Address P A W) (z : W) (h : r.Seen (resume L a)) :
    ∃ i, Respond (resume L a) z (r.state i) := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨i,hi,hq⟩ := r.fair (.inr (a,z)) n
  refine ⟨i+1, hq ?_⟩
  rcases lt_or_eq_of_le hi with hl|rfl
  · exact (r.advance hl).front _ hn
  · exact hn

theorem recover [Nonempty W] (J : Job W) (ha : ∃ a, resume L a = J)
    (h : r.Seen J) :
    Holds J.left J.turn J.side (fun zs => Recurrent r.cut bit (J.out zs)) := by
  obtain ⟨a,rfl⟩ := ha
  generalize he : (resume L a).left = l
  induction l generalizing a with
  | zero =>
    obtain ⟨i,hi⟩ := r.answer a (Classical.arbitrary W) h
    rw [Respond,ite_eq_left he] at hi
    exact r.polarity hi
  | succ l ih =>
    let child : W → Address P A W :=
      fun z => (a.1,a.2.1,a.2.2.1,a.2.2.2 ++ [z])
    have eq (z : W) : resume L (child z) = (resume L a).next z := by
      simp [child,resume,List.foldl_append]
    have step (z : W) (hz : r.Seen ((resume L a).next z)) :
        Holds l (!(resume L a).turn) (resume L a).side
          (fun zs => Recurrent r.cut bit ((resume L a).out (z :: zs))) := by
      have hs := ih (child z) (by rwa [eq]) (by rw [eq]; simp [Job.next,he])
      rw [eq] at hs
      exact hs
    rw [holds_step]
    split <;> rename_i ht
    · obtain ⟨i,hi⟩ := r.answer a (Classical.arbitrary W) h
      simp only [Respond,he,Nat.succ_ne_zero,ht,↓reduceIte] at hi
      obtain ⟨z,hz⟩ := hi
      exact ⟨z,step z ⟨i,hz⟩⟩
    · intro z
      obtain ⟨i,hi⟩ := r.answer a z h
      simp only [Respond,he,Nat.succ_ne_zero,ht,↓reduceIte] at hi
      exact step z ⟨i,hi⟩

theorem determined [Nonempty W] : DeterminedOn L bit r.cut := by
  intro p
  obtain ⟨i,_,a,ha⟩ := r.fair (.inl p) 0
  exact ⟨a,fun w => r.recover _ ⟨(p,a,w,[]),rfl⟩ ⟨i+1,ha w⟩⟩

end Run

theorem common_cut [Countable P] [Countable A] [Countable W] [Nonempty P] [Nonempty W]
    (h : Extendible L bit E V) (hs : V s) (he : Monotone E)
    (N : T) (hn : ∀ t, V t → t.cut ≤ N) :
    ∃ I : T → Prop, I s.cut ∧ (∀ x, I x → x < N) ∧
      (∀ x y, I x → y ≤ x → I y) ∧ (∀ x, I x → ∃ y, I y ∧ x < y) ∧
      (∀ x, I x → I (E x)) ∧ DeterminedOn L bit I := by
  obtain ⟨r,hr,hv⟩ := schedule h hs
  refine ⟨r.cut, ⟨0,by rw [hr]⟩,?_,fun _ _ hx hy => r.down hx hy,
    fun _ hx => r.noLast hx, fun _ hx => r.closed he hx, r.determined⟩
  rintro x ⟨i,hi⟩
  exact lt_of_le_of_lt hi (lt_of_lt_of_le (r.step i).lt (hn _ (hv (i+1))))

end Replay.Lower
