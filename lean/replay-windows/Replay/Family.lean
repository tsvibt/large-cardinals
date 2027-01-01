module
public import Replay.Names
public import Replay.Service

@[expose] public section

/-! Interpret countable names coordinatewise, including actual services
of finite winning plays. An extra countable family of finitary operations
can be fixed arbitrarily before taking the common cut. -/
set_option autoImplicit false
open Filter
namespace Replay.Product
open Lower Upper
noncomputable section

structure Data (d n : ℕ) where
  num : ℕ := 0
  word : Word n := zero n
  table : Table d n := blank d n
  policy : Policy n := idle n
  state : View ℕ (Word n) := view 0 [] [] []
  left : ℕ := 0

variable {d n : ℕ}

/-- Record the new designation or the actual next word, as applicable. -/
def witness (s : View ℕ (Word n)) (q : Ask d n) (t : View ℕ (Word n))
    (p : Policy n) (w : Word n) : Prop :=
  match q with
  | .inl P => ∀ u, t.front (register P p u)
  | .inr (a,z) =>
    let J := resume register a
    s.front J → if J.left = 0 then t.marked J.row
    else t.front (J.next (if J.turn = J.side then w else z))

theorem witness_of_serve {s t : View ℕ (Word n)} {q : Ask d n}
    (hs : Serve register s q t) : ∃ p w, witness s q t p w := by
  classical
  rcases q with P|⟨a,z⟩
  · obtain ⟨p,h⟩ := hs
    exact ⟨p,zero n,h⟩
  · let J := resume register a
    refine ⟨idle n,?_⟩
    by_cases hf : s.front J
    · have h : Respond J z t := hs hf
      change ∃ w, s.front J → if J.left = 0 then t.marked J.row
        else t.front (J.next (if J.turn = J.side then w else z))
      unfold Respond at h
      split at h
      · exact ⟨zero n,fun _ => by simp [*]⟩
      · split at h
        · obtain ⟨w,hw⟩ := h
          exact ⟨w,fun _ => by simp [*]⟩
        · exact ⟨zero n,fun _ => by simp [*]⟩
    · exact ⟨zero n,fun hh => (hf hh).elim⟩

def Success (x : Data d n) (q : Ask d n) (y : Data d n) : Prop :=
  y.left = x.left - 3 ∧ Budget d y.left y.state ∧ Advance readBit x.state y.state ∧
  2 ^ x.state.cut ≤ y.state.cut ∧ witness x.state q y.state y.policy y.word

theorem succeeds {x : Data d n} (q : Ask d n)
    (hw : Budget d x.left x.state) (hk : 5 ≤ x.left) : ∃ y, Success x q y := by
  obtain ⟨k,he⟩ : ∃ k, x.left = k+5 := ⟨x.left-5,by omega⟩
  rw [he] at hw
  obtain ⟨t,ht,ha,hg,hq⟩ := finite_extension hw q
  obtain ⟨p,w,hpw⟩ := witness_of_serve hq
  exact ⟨{state := t, left := k+2, policy := p, word := w}, by
    unfold Success
    exact ⟨by simp [he],ht,ha,hg,hpw⟩⟩

def execute (x : Data d n) (q : Ask d n) : Data d n := by
  classical
  exact if h : ∃ y, Success x q y then h.choose else x

theorem execute_spec {x : Data d n} (q : Ask d n)
    (hw : Budget d x.left x.state) (hk : 5 ≤ x.left) : Success x q (execute x q) := by
  rw [execute,dite_eq_left (succeeds q hw hk)]
  exact (succeeds q hw hk).choose_spec

def findHit (w : Word n) (a b : ℕ) : ℕ := by
  classical
  exact if h : Flash readBit w a b then h.choose else 0

theorem found {w : Word n} {a b : ℕ} (h : Flash readBit w a b) :
    a ≤ findHit w a b ∧ findHit w a b < b ∧ readBit w (findHit w a b) = true := by
  rw [findHit,dite_eq_left h]
  exact h.choose_spec

structure Family (d : ℕ) where
  size : ℕ → ℕ
  extra : ℕ → (i : ℕ) → List (Data d (size i)) → Data d (size i)

namespace Family
variable (G : Family d)

/-- Slots 0 through 8 name the root, a service, a replay service, output,
current time, its exponential, a hit, the horizon and the initial cut.
All operations from slot 9 onward are supplied by the caller. -/
def op (i : ℕ) : ℕ → List (Data d (G.size i)) → Data d (G.size i)
  | 0, _ => {state := view (i+1) [] [] [], left := i+1}
  | 1, x :: p :: _ => execute x (.inl p.table)
  | 2, x :: p :: a :: w :: z :: zs =>
    execute x (.inr ((p.table,a.policy,w.word,zs.map Data.word),z.word))
  | 3, p :: a :: w :: zs =>
    {word := (register p.table a.policy w.word).out (zs.map Data.word)}
  | 4, x :: _ => {num := x.state.cut}
  | 5, x :: _ => {num := 2^x.num}
  | 6, w :: a :: b :: _ => {num := findHit w.word a.num b.num}
  | 7, _ => {num := G.size i}
  | 8, _ => {num := i+1}
  | k+9, xs => G.extra k i xs
  | _, _ => {}

def eval (i : ℕ) : Name → Data d (G.size i)
  | .app k xs => G.op i k (xs.map (eval i))

theorem extra_spec (k i : ℕ) (xs : List Name) :
    G.eval i (.app (k+9) xs) = G.extra k i (xs.map (G.eval i)) := by
  rw [eval,op]

def num (x : Name) (i : ℕ) := (G.eval i x).num
def word (x : Name) (i : ℕ) := (G.eval i x).word
def tab (x : Name) (i : ℕ) := (G.eval i x).table
def pol (x : Name) (i : ℕ) := (G.eval i x).policy
def st (x : Name) (i : ℕ) := (G.eval i x).state
def left (x : Name) (i : ℕ) := (G.eval i x).left

abbrev Tick := Time G.num

def exp (x : G.Tick) := stamp G.num (.app 5 [rep x])
def horizon := stamp G.num (.app 7 [])
def start := stamp G.num (.app 8 [])
def now (s : Name) := stamp G.num (.app 4 [s])

theorem exp_eq (x : G.Tick) : ∀ᶠ i in U, coord (G.exp x) i = 2 ^ coord x i := by
  apply (coord_stamp G.num (.app 5 [rep x])).mono
  intro i h
  exact h.trans (by simp [num,eval,op,coord])

theorem exp_mono : Monotone G.exp := by
  intro x y h
  apply loc_le.mpr
  apply ((G.exp_eq x).and ((G.exp_eq y).and (loc_le.mp h))).mono
  rintro i ⟨hx,hy,hl⟩
  rw [hx,hy]
  exact Nat.pow_le_pow_right (by decide) hl

theorem horizon_eq : ∀ᶠ i in U, coord G.horizon i = G.size i := by
  apply (coord_stamp G.num (.app 7 [])).mono
  exact fun i h => h.trans (by simp [num,eval,op])

theorem start_eq : ∀ᶠ i in U, coord G.start i = i+1 := by
  apply (coord_stamp G.num (.app 8 [])).mono
  exact fun i h => h.trans (by simp [num,eval,op])

theorem now_eq (x : Name) : ∀ᶠ i in U, coord (G.now x) i = (G.st x i).cut := by
  apply (coord_stamp G.num (.app 4 [x])).mono
  exact fun i h => h.trans (by simp [num,eval,op,st])

def digit (w : Name) (x : G.Tick) : Bool :=
  bitLim fun i => readBit (G.word w i) (coord x i)

theorem digit_eq (w : Name) (x : G.Tick) :
    ∀ᶠ i in U, readBit (G.word w i) (coord x i) = G.digit w x := agrees _

theorem window (w x y : Name) :
    Flash G.digit w (G.now x) (G.now y) ↔
      ∀ᶠ i in U, Flash readBit (G.word w i) (G.st x i).cut (G.st y i).cut := by
  constructor
  · rintro ⟨j,hl,hr,hb⟩
    apply ((G.now_eq x).and ((G.now_eq y).and ((loc_le.mp hl).and
      ((loc_lt.mp hr).and (G.digit_eq w j))))).mono
    rintro i ⟨hx,hy,ha,hc,he⟩
    exact ⟨coord j i,hx ▸ ha,hy ▸ hc,he.trans hb⟩
  · intro h
    let j := stamp G.num (.app 6 [w,.app 4 [x],.app 4 [y]])
    have hj : ∀ᶠ i in U, coord j i =
        findHit (G.word w i) (G.st x i).cut (G.st y i).cut := by
      apply (coord_stamp G.num (.app 6 [w,.app 4 [x],.app 4 [y]])).mono
      exact fun i e => e.trans (by simp [num,eval,op,word,st])
    have H : ∀ᶠ i in U, coord (G.now x) i ≤ coord j i ∧ coord j i < coord (G.now y) i ∧
        readBit (G.word w i) (coord j i) = true := by
      apply (h.and (hj.and ((G.now_eq x).and (G.now_eq y)))).mono
      rintro i ⟨hi,he,hx,hy⟩
      rw [hx,hy,he]
      exact found hi
    obtain ⟨_,⟨_,_,ht⟩,hd⟩ := (H.and (G.digit_eq w j)).exists
    exact ⟨j,loc_le.mpr (H.mono fun _ h => h.1),loc_lt.mpr (H.mono fun _ h => h.2.1),
      hd.symm.trans ht⟩

end Family
end
end Replay.Product
