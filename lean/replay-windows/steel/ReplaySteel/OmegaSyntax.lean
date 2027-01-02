module
public import Replay.WSequence
public import Replay.RelayLower

@[expose] public section
/-! Relational interpretation of pure PA. A variable map sends de Bruijn
indices to Replay names. The next unused name is threaded by W.Pred. -/
open Replay.Refutation.Hilbert Replay.Refutation.Hilbert.W Replay.Host Replay.Host.Arith
namespace ReplaySteel.Interpret

/-- One recursion equation at each pair of consecutive arguments. -/
def steps (o f : ℕ) (step : ℕ → ℕ → Pred) : Pred :=
  allP fun i => imp (mem i o) (allP fun j => imp (successor i j)
    (allP fun u => imp (app f i u) (allP fun v => imp (app f j v) (step u v))))

def iterateP (o start y z : ℕ) (step : ℕ → ℕ → Pred) : Pred :=
  exP fun f => conj (funTo f o o) (conj (app f y z)
    (conj (exP fun e => conj (zero e) (app f e start)) (steps o f step)))

def sumP (o x y z : ℕ) : Pred := iterateP o x y z successor

def productP (o x y z : ℕ) : Pred :=
  exP fun e => conj (zero e) (iterateP o e y z fun u v => sumP o u x v)

/-- Both subterms are evaluated in the same extended context. -/
def two (p q : ℕ → Pred) (r : ℕ → ℕ → Pred) : Pred :=
  exP fun x => exP fun y => conj (p x) (conj (q y) (r x y))

/-- The fallback branches outside PureTm and Pure denote falsity.
The correctness theorems require the corresponding syntactic proofs. -/
def value (o : ℕ) (v : ℕ → ℕ) : Tm Empty → ℕ → Pred
  | .var i, z => eqv z (v i)
  | .zero, z => zero z
  | .next a, z => exP fun x => conj (value o v a x) (successor x z)
  | .add a b, z => two (value o v a) (value o v b) fun x y => sumP o x y z
  | .mul a b, z => two (value o v a) (value o v b) fun x y => productP o x y z
  | _, _ => fun _ => .bot

def formula (o : ℕ) (v : ℕ → ℕ) : Fm Empty → Pred
  | .lt a b => two (value o v a) (value o v b) mem
  | .eq a b => two (value o v a) (value o v b) eqv
  | .neg p => neg (formula o v p)
  | .conj p q => conj (formula o v p) (formula o v q)
  | .imp p q => imp (formula o v p) (formula o v q)
  | .all p => allP fun x => imp (mem x o) (formula o (push x v) p)
  | .ex p => exP fun x => conj (mem x o) (formula o (push x v) p)
  | _ => fun _ => .bot

/-- For closed formulas we need no initial names. -/
def sentence (p : Fm Empty) : Form :=
  exP (fun o => conj (omega o) (formula o id p)) 0

def feedback : Form := sentence PA.feedback

section Semantics
variable {D : Type} (R : D → D → Prop) (s : ℕ → D)

def Run (o start y z : D) (step : D → D → Prop) : Prop :=
  ∃ f, FunTo R f o o ∧ App R f y z ∧ (∃ e, EmptySet R e ∧ App R f e start) ∧
    ∀ i, R i o → ∀ j, Successor R i j → ∀ u, App R f i u → ∀ v, App R f j v → step u v

def Sum (o x y z : D) := Run R o x y z (Successor R)

def Product (o x y z : D) :=
  ∃ e, EmptySet R e ∧ Run R o e y z (fun u v => Sum R o u x v)

theorem sumP_eval {o x y z n : ℕ} (ho : o < n) (hx : x < n) (hy : y < n) (hz : z < n) :
    (sumP o x y z n).eval R s ↔ Sum R (s o) (s x) (s y) (s z) := by
  simp (disch := omega) only [sumP,iterateP,steps,Sum,Run,exP_eval,conj_eval,funTo_eval,
    app_eval,zero_eval,allP_eval,imp_eval,mem_eval,successor_eval,assign_same,assign_lt]

theorem productP_eval {o x y z n : ℕ} (ho : o < n) (hx : x < n) (hy : y < n) (hz : z < n) :
    (productP o x y z n).eval R s ↔ Product R (s o) (s x) (s y) (s z) := by
  simp (disch := omega) only [productP,iterateP,steps,Product,Run,exP_eval,conj_eval,funTo_eval,
    app_eval,zero_eval,allP_eval,imp_eval,mem_eval,successor_eval,sumP_eval,assign_same,assign_lt]

end Semantics
end ReplaySteel.Interpret
