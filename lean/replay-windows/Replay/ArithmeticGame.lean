module
public import Replay.ArithmeticAtoms
public import Replay.Countermodel

@[expose] public section

/-! A single arithmetic sentence per fixed depth. The budget, horizon,
capacity and certificate remain ordinary number variables. The recursion
on d expands the word tail and the finitely many possible replay lengths. -/
set_option autoImplicit false
namespace Replay.Host.Arith

variable {X : Type} [LinearOrder X] {R : Probe X}
  (B : Binary R) (c : Empty → X) (ρ : ℕ → X)

/-- First bind the enlarged save set, then the next word. The same
continuation is used under either ownership of the word. -/
def fight (d : ℕ) (N cap v k : Tm Empty) (s : Record (Tm Empty))
    (P A p a w : Tm Empty) : ℕ → Bool → List (Tm Empty) → Tm Empty → Fm Empty
  | 0, _, zs, S => finish d N cap v k s P A p a w zs S
  | m+1, turn, zs, S =>
    let next := fight d N.up.up cap.up.up v.up.up k.up.up (recordUp (recordUp s))
      P.up.up A.up.up p.up.up a.up.up w.up.up m (!turn)
      ((zs.map Tm.up).map Tm.up ++ [.var 0]) (.var 1)
    let own : Fm Empty := .bit turn a.up .zero
    .ex (.conj (old S.up (.var 0))
      (.conj (saved d N.up cap.up (.var 0) p.up a.up w.up (zs.map Tm.up))
        (.conj (.imp own (.ex next)) (.imp (.neg own) (.all next)))))

@[simp] theorem eval_fight (d : ℕ) (N cap v k : Tm Empty) (s : Record (Tm Empty))
    (P A p a w : Tm Empty) (m : ℕ) (turn : Bool) (zs : List (Tm Empty)) (S : Tm Empty) :
    Fm.eval B c ρ (fight d N cap v k s P A p a w m turn zs S) ↔
      (Format.mk (B := B) (Tm.eval B c ρ N) (Tm.eval B c ρ cap) d).fight
        (Tm.eval B c ρ v) (Tm.eval B c ρ k) (recordEval B c ρ s)
        (Tm.eval B c ρ P) (Tm.eval B c ρ A) (Tm.eval B c ρ p) (Tm.eval B c ρ a)
        (Tm.eval B c ρ w) m turn (zs.map (Tm.eval B c ρ)) (Tm.eval B c ρ S) := by
  induction m generalizing ρ N cap v k s P A p a w turn zs S with
  | zero => simp only [fight, Format.fight, eval_finish]
  | succ m ih =>
    simp only [fight, Format.fight, Fm.eval, eval_old, eval_saved, ih, eval_record_up,
      List.map_append, List.map_cons, List.map_nil, eval_list_up, Tm.eval_up, Tm.eval, Ne]
    rfl

/-- All extensions of the accumulated prefix by fewer than m words.
Stopping at the current prefix checks a saved boundary. Extending it
introduces one new universal number variable. -/
def replay (d : ℕ) (N cap v k : Tm Empty) (s : Record (Tm Empty))
    (P A p a w : Tm Empty) : ℕ → List (Tm Empty) → Fm Empty
  | 0, _ => .eq .zero .zero
  | m+1, zs =>
    .conj
      (.imp (saved d N cap s.saves p a w zs)
        (fight d N cap v k s P A p a w (d-zs.length) (Format.turnAt zs.length) zs s.saves))
      (.all (replay d N.up cap.up v.up k.up (recordUp s) P.up A.up p.up a.up w.up
        m (zs.map Tm.up ++ [.var 0])))

omit [LinearOrder X] in
private theorem extensions (zs : List X) (m : ℕ) (D : List X → Prop) :
    (D zs ∧ ∀ x, ∀ ys : List X, ys.length < m → D ((zs ++ [x]) ++ ys)) ↔
      ∀ ys : List X, ys.length < m+1 → D (zs ++ ys) := by
  constructor
  · rintro ⟨h, h'⟩ (_ | ⟨x, ys⟩) hy
    · simpa using h
    · simpa using h' x ys (Nat.lt_of_succ_lt_succ hy)
  · intro h
    refine ⟨by simpa using h [] (Nat.succ_pos _), fun x ys hy => ?_⟩
    simpa using h (x :: ys) (Nat.succ_lt_succ hy)

def replayAt (F : Format B) (v k : X) (s : Record X) (P A p a w : X) (zs : List X) : Prop :=
  F.saved s.saves p a w zs →
    F.fight v k s P A p a w (F.d-zs.length) (Format.turnAt zs.length) zs s.saves

@[simp] theorem eval_replay (d : ℕ) (N cap v k : Tm Empty) (s : Record (Tm Empty))
    (P A p a w : Tm Empty) (m : ℕ) (zs : List (Tm Empty)) :
    Fm.eval B c ρ (replay d N cap v k s P A p a w m zs) ↔
      ∀ ys : List X, ys.length < m →
        replayAt B (Format.mk (B := B) (Tm.eval B c ρ N) (Tm.eval B c ρ cap) d)
          (Tm.eval B c ρ v) (Tm.eval B c ρ k) (recordEval B c ρ s)
          (Tm.eval B c ρ P) (Tm.eval B c ρ A) (Tm.eval B c ρ p) (Tm.eval B c ρ a)
          (Tm.eval B c ρ w) (zs.map (Tm.eval B c ρ) ++ ys) := by
  induction m generalizing ρ N cap v k s P A p a w zs with
  | zero => simp [replay, Fm.eval]
  | succ m ih =>
    rw [← extensions]
    simp only [replay, Fm.eval, eval_saved, eval_fight, ih, eval_record_up, List.map_append,
      List.map_cons, List.map_nil, eval_list_up, Tm.eval_up, Tm.eval, replayAt, List.length_map]
    rfl

/-- In the first branch the innermost variables are w,A,P. In the
other two branches they are w,a,p,A,P, with p,a an older registration. -/
def step (d : ℕ) (N cap v k : Tm Empty) (s : Record (Tm Empty)) : Fm Empty :=
  let fresh := fight d N.up.up.up cap.up.up.up v.up.up.up k.up.up.up
    (recordUp (recordUp (recordUp s))) (.var 2) (.var 1) (.var 2) (.var 1) (.var 0)
    d true [] s.saves.up.up.up
  let n := N.up.up.up.up.up
  let c := cap.up.up.up.up.up
  let V := v.up.up.up.up.up
  let K := k.up.up.up.up.up
  let r := recordUp (recordUp (recordUp (recordUp (recordUp s))))
  let older := Fm.imp (ticket d n c s.book.up.up.up.up.up (.var 2) (.var 1))
    (fight d n c V K r (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)
      d true [] s.saves.up.up.up.up.up)
  let resume := replay d n c V K r (.var 4) (.var 3) (.var 2) (.var 1) (.var 0) d []
  .all (.ex (.conj (.all fresh)
    (.conj (.all (.all (.all older))) (.all (.all (.all resume))))))

@[simp] theorem eval_step (d : ℕ) (N cap v k : Tm Empty) (s : Record (Tm Empty)) :
    Fm.eval B c ρ (step d N cap v k s) ↔
      (Format.mk (B := B) (Tm.eval B c ρ N) (Tm.eval B c ρ cap) d).step
        (Tm.eval B c ρ v) (Tm.eval B c ρ k) (recordEval B c ρ s) := by
  simp only [step, Fm.eval, eval_fight, eval_ticket, eval_replay, eval_record_up,
    List.map_nil, List.nil_append, Tm.eval_up, Tm.eval, push]
  rfl

/-- The initial position is marked. Every marked position with
successor budget has a certified transition at the preceding budget. -/
def valid (d : ℕ) (N cap K V : Tm Empty) : Fm Empty :=
  let n := N.up.up.up.up.up
  let c := cap.up.up.up.up.up
  let v := V.up.up.up.up.up
  let r : Record (Tm Empty) := ⟨.var 3, .var 2, .var 1, .var 0⟩
  let closed := Fm.imp (marked d n c v (.next (.var 4)) r) (step d n c v (.var 4) r)
  .conj (marked d N cap V K ⟨K, .zero, .zero, .zero⟩) (.all (.all (.all (.all (.all closed)))))

@[simp] theorem eval_valid (d : ℕ) (N cap K V : Tm Empty) :
    Fm.eval B c ρ (valid d N cap K V) ↔
      (Format.mk (B := B) (Tm.eval B c ρ N) (Tm.eval B c ρ cap) d).valid
        (Tm.eval B c ρ K) (Tm.eval B c ρ V) := by
  simp only [valid, Fm.eval, eval_marked, eval_step, Tm.eval_up, Tm.eval, push]
  rfl

/-- The only variables used are bound by the sentence. In order of
introduction they are the budget, horizon, address cap and certificate. -/
def certQ (d : ℕ) : Fm Empty :=
  .all (.imp (.lt .zero (.var 0))
    (.ex (.ex (.ex (.conj (.lt (.var 3) (.var 2)) (valid d (.var 2) (.var 1) (.var 3) (.var 0)))))))

@[simp] theorem eval_certQ (d : ℕ) :
    Fm.eval B Empty.elim ρ (certQ d) ↔ B.CertQ d := by
  simp only [certQ, Fm.eval, eval_valid, Tm.eval, push, Binary.CertQ]

end Replay.Host.Arith
