module
public import Replay.Syntax
public import Replay.Names

@[expose] public section

/-! Countable ground terms for arithmetic, witnesses and failures of
induction steps. Only the selected elements depend on a host. -/
set_option autoImplicit false
namespace Replay.Host.Ground
open Arith

inductive G
  | zero
  | next (x : G)
  | add (x y : G)
  | mul (x y : G)
  | power (x : G)
  | key (x y : G)
  | dec (x y : G)
  | pick (p : Fm Empty) (xs : List G)
  | fail (p : Fm Empty) (xs : List G)
  | bad (p : Fm Empty) (xs : List G)
  | name (n : ℕ)

noncomputable section
variable {X : Type} [LinearOrder X] {R : Probe X} (B : Binary R)

omit [LinearOrder X] in
def witness (z : X) (P : X → Prop) : X := by
  classical
  exact if h : ∃ x, P x then h.choose else z

omit [LinearOrder X] in
theorem witness_spec (z : X) (P : X → Prop) (h : ∃ x, P x) : P (witness z P) := by
  rw [witness,dite_eq_left h]
  exact h.choose_spec

def holds (p : Fm Empty) (vs : List X) (x : X) : Prop :=
  Fm.eval B Empty.elim (push x (fun i => vs.getD i R.ops.base)) p

variable (a : X)

/-- All additional names may denote the same arbitrary element.
This lets a ground proof test a formula at a free input. -/
def G.eval : G → X
  | .zero => R.ops.base
  | .next x => R.ops.next (eval x)
  | .add x y => R.ops.plus (eval x) (eval y)
  | .mul x y => R.ops.times (eval x) (eval y)
  | .power x => R.exp (eval x)
  | .key x y => B.key (eval x) (eval y)
  | .dec x y => R.dec (eval x) (eval y)
  | .pick p xs => witness R.ops.base (holds B p (xs.map eval))
  | .fail p xs => witness R.ops.base (fun x => ¬ holds B p (xs.map eval) x)
  | .bad p xs => witness R.ops.base (fun x =>
    holds B p (xs.map eval) x ∧ ¬ holds B p (xs.map eval) (R.ops.next x))
  | .name _ => a

def env (xs : List G) (i : ℕ) : X := (xs.map (G.eval B a)).getD i R.ops.base

@[simp] theorem G.eval_zero : G.eval B a .zero = R.ops.base := by rw [G.eval]
@[simp] theorem G.eval_next (x : G) :
    G.eval B a (.next x) = R.ops.next (G.eval B a x) := by rw [G.eval]
@[simp] theorem G.eval_add (x y : G) :
    G.eval B a (.add x y) = R.ops.plus (G.eval B a x) (G.eval B a y) := by rw [G.eval]
@[simp] theorem G.eval_mul (x y : G) :
    G.eval B a (.mul x y) = R.ops.times (G.eval B a x) (G.eval B a y) := by rw [G.eval]
@[simp] theorem G.eval_power (x : G) : G.eval B a (.power x) = R.exp (G.eval B a x) := by rw [G.eval]
@[simp] theorem G.eval_key (x y : G) :
    G.eval B a (.key x y) = B.key (G.eval B a x) (G.eval B a y) := by rw [G.eval]
@[simp] theorem G.eval_dec (x y : G) :
    G.eval B a (.dec x y) = R.dec (G.eval B a x) (G.eval B a y) := by rw [G.eval]
@[simp] theorem G.eval_name (n : ℕ) : G.eval B a (.name n) = a := by rw [G.eval]

theorem pick_spec (p : Fm Empty) (xs : List G)
    (h : ∃ x, Fm.eval B Empty.elim (push x (env B a xs)) p) :
    Fm.eval B Empty.elim (push (G.eval B a (.pick p xs)) (env B a xs)) p := by
  rw [G.eval]
  exact witness_spec R.ops.base (holds B p (xs.map (G.eval B a))) h

theorem fail_spec (p : Fm Empty) (xs : List G)
    (h : ∃ x, ¬ Fm.eval B Empty.elim (push x (env B a xs)) p) :
    ¬ Fm.eval B Empty.elim (push (G.eval B a (.fail p xs)) (env B a xs)) p := by
  rw [G.eval]
  exact witness_spec R.ops.base (fun x => ¬ holds B p (xs.map (G.eval B a)) x) h

theorem bad_spec (p : Fm Empty) (xs : List G)
    (h : ∃ x, Fm.eval B Empty.elim (push x (env B a xs)) p ∧
      ¬ Fm.eval B Empty.elim (push (R.ops.next x) (env B a xs)) p) :
    Fm.eval B Empty.elim (push (G.eval B a (.bad p xs)) (env B a xs)) p ∧
      ¬ Fm.eval B Empty.elim (push (R.ops.next (G.eval B a (.bad p xs))) (env B a xs)) p := by
  rw [G.eval]
  exact witness_spec R.ops.base (fun x => holds B p (xs.map (G.eval B a)) x ∧
    ¬ holds B p (xs.map (G.eval B a)) (R.ops.next x)) h

end

/-! Each constructor receives a fixed tag. The read operations are
total and only their behavior on encoded inputs is used. -/
namespace Coding

def term : Tm Empty → Product.Name
  | .var i => .app 0 [.app i []]
  | .param p => p.elim
  | .zero => .app 1 []
  | .next a => .app 2 [term a]
  | .add a b => .app 3 [term a,term b]
  | .mul a b => .app 4 [term a,term b]
  | .power a => .app 5 [term a]
  | .key a b => .app 6 [term a,term b]
  | .dec a b => .app 7 [term a,term b]

def readTerm : Product.Name → Tm Empty
  | .app 0 [.app i _] => .var i
  | .app 2 [a] => .next (readTerm a)
  | .app 3 [a,b] => .add (readTerm a) (readTerm b)
  | .app 4 [a,b] => .mul (readTerm a) (readTerm b)
  | .app 5 [a] => .power (readTerm a)
  | .app 6 [a,b] => .key (readTerm a) (readTerm b)
  | .app 7 [a,b] => .dec (readTerm a) (readTerm b)
  | _ => .zero

@[simp] theorem read_term (t : Tm Empty) : readTerm (term t) = t := by
  induction t with
  | param p => exact p.elim
  | _ => simp_all only [term,readTerm]

def form : Fm Empty → Product.Name
  | .lt a b => .app 0 [term a,term b]
  | .eq a b => .app 1 [term a,term b]
  | .bit false a b => .app 2 [term a,term b]
  | .bit true a b => .app 3 [term a,term b]
  | .same w v i j => .app 4 [term w,term v,term i,term j]
  | .neg p => .app 5 [form p]
  | .conj p q => .app 6 [form p,form q]
  | .imp p q => .app 7 [form p,form q]
  | .all p => .app 8 [form p]
  | .ex p => .app 9 [form p]

def readForm : Product.Name → Fm Empty
  | .app 0 [a,b] => .lt (readTerm a) (readTerm b)
  | .app 1 [a,b] => .eq (readTerm a) (readTerm b)
  | .app 2 [a,b] => .bit false (readTerm a) (readTerm b)
  | .app 3 [a,b] => .bit true (readTerm a) (readTerm b)
  | .app 4 [w,v,i,j] => .same (readTerm w) (readTerm v) (readTerm i) (readTerm j)
  | .app 5 [p] => .neg (readForm p)
  | .app 6 [p,q] => .conj (readForm p) (readForm q)
  | .app 7 [p,q] => .imp (readForm p) (readForm q)
  | .app 8 [p] => .all (readForm p)
  | .app 9 [p] => .ex (readForm p)
  | _ => .eq .zero .zero

@[simp] theorem read_form (p : Fm Empty) : readForm (form p) = p := by
  induction p with
  | bit b w i => cases b <;> simp only [form,readForm,read_term]
  | _ => simp_all only [form,readForm,read_term]

mutual
  def ground : G → Product.Name
    | .zero => .app 0 []
    | .next x => .app 1 [ground x]
    | .add x y => .app 2 [ground x,ground y]
    | .mul x y => .app 3 [ground x,ground y]
    | .power x => .app 4 [ground x]
    | .key x y => .app 5 [ground x,ground y]
    | .dec x y => .app 6 [ground x,ground y]
    | .pick p xs => .app 7 (form p :: args xs)
    | .fail p xs => .app 8 (form p :: args xs)
    | .bad p xs => .app 9 (form p :: args xs)
    | .name i => .app 10 [.app i []]
  def args : List G → List Product.Name
    | [] => []
    | x :: xs => ground x :: args xs
end

mutual
  def readGround : Product.Name → G
    | .app 1 [x] => .next (readGround x)
    | .app 2 [x,y] => .add (readGround x) (readGround y)
    | .app 3 [x,y] => .mul (readGround x) (readGround y)
    | .app 4 [x] => .power (readGround x)
    | .app 5 [x,y] => .key (readGround x) (readGround y)
    | .app 6 [x,y] => .dec (readGround x) (readGround y)
    | .app 7 (p :: xs) => .pick (readForm p) (readArgs xs)
    | .app 8 (p :: xs) => .fail (readForm p) (readArgs xs)
    | .app 9 (p :: xs) => .bad (readForm p) (readArgs xs)
    | .app 10 [.app i _] => .name i
    | _ => .zero
  def readArgs : List Product.Name → List G
    | [] => []
    | x :: xs => readGround x :: readArgs xs
end

mutual
  theorem read_ground (x : G) : readGround (ground x) = x := by
    cases x with
    | zero => rfl
    | name i => rfl
    | next x | power x => simp only [ground,readGround,read_ground x]
    | add x y | mul x y | key x y | dec x y =>
      simp only [ground,readGround,read_ground x,read_ground y]
    | pick p xs | fail p xs | bad p xs =>
      simp only [ground,readGround,read_form,read_args xs]
  theorem read_args (xs : List G) : readArgs (args xs) = xs := by
    cases xs with
    | nil => rfl
    | cons x xs => simp only [args,readArgs,read_ground x,read_args xs]
end

end Coding

instance : Countable G :=
  Function.Injective.countable (f := Coding.ground)
    (Function.LeftInverse.injective Coding.read_ground)

end Replay.Host.Ground
