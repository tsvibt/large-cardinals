module
public import Replay.Projection
public import Replay.Names

@[expose] public section

/-! A uniform alternating word prefix for formulas. Index zero denotes the
innermost bound word. The compiled matrix sees the newly quantified tracks
in chronological order, followed by the original environment. -/
set_option autoImplicit false
namespace Replay.Logic

inductive Formula (A : Type) where
  | atom (a : A) (args : List ℕ)
  | neg (f : Formula A)
  | conj (f g : Formula A)
  | ex (f : Formula A)

inductive Matrix (A : Type) where
  | atom (a : A) (args : List ℕ)
  | neg (f : Matrix A)
  | conj (f g : Matrix A)

variable {A W : Type}

def Formula.eval (f : Formula A) (D : A → List W → Prop) (w : W) (env : List W) : Prop :=
  match f with
  | .atom a args => D a (args.map fun i => env.getD i w)
  | .neg p => ¬ p.eval D w env
  | .conj p q => p.eval D w env ∧ q.eval D w env
  | .ex p => ∃ x, p.eval D w (x :: env)

def Matrix.eval (f : Matrix A) (D : A → List W → Prop) (w : W) (env : List W) : Prop :=
  match f with
  | .atom a args => D a (args.map fun i => env.getD i w)
  | .neg p => ¬ p.eval D w env
  | .conj p q => p.eval D w env ∧ q.eval D w env

def Matrix.rename (f : Matrix A) (ρ : ℕ → ℕ) : Matrix A :=
  match f with
  | .atom a args => .atom a (args.map ρ)
  | .neg p => .neg (p.rename ρ)
  | .conj p q => .conj (p.rename ρ) (q.rename ρ)

theorem Matrix.eval_rename (f : Matrix A) (ρ : ℕ → ℕ) (D : A → List W → Prop)
    (w : W) {env env' : List W} (he : ∀ i, env.getD (ρ i) w = env'.getD i w) :
    (f.rename ρ).eval D w env ↔ f.eval D w env' := by
  induction f with
  | atom a args => simp only [rename,eval,List.map_map,Function.comp_def,he]
  | neg f ih => exact not_congr ih
  | conj f g ih jh => exact and_congr ih jh

theorem alt_congr {n : ℕ} {t : Bool} {P Q : List W → Prop}
    (h : ∀ zs, zs.length = n → (P zs ↔ Q zs)) : Alt n t P ↔ Alt n t Q := by
  induction n generalizing t P Q with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [Alt,Alt]
    have step (x : W) : Alt n (!t) (fun zs => P (x :: zs)) ↔
        Alt n (!t) (fun zs => Q (x :: zs)) :=
      ih fun zs hz => h _ (by simp [hz])
    split
    · exact exists_congr step
    · exact forall_congr' step

theorem alt_not (n : ℕ) (t : Bool) (P : List W → Prop) :
    (¬ Alt n (!t) P) ↔ Alt n t (fun zs => ¬ P zs) := by
  induction n generalizing t P with
  | zero => rfl
  | succ n ih =>
    cases t <;> simp only [Alt,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ↓reduceIte,not_forall,not_exists]
    · exact forall_congr' (fun x => ih true (fun zs => P (x :: zs)))
    · exact exists_congr (fun x => ih false (fun zs => P (x :: zs)))

theorem alt_const [Nonempty W] (n : ℕ) (t : Bool) (p : Prop) :
    Alt n t (fun _ : List W => p) ↔ p := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [Alt,ih]

theorem alt_conj_l [Nonempty W] (n : ℕ) (t : Bool) (p : Prop) (Q : List W → Prop) :
    Alt n t (fun ys => p ∧ Q ys) ↔ p ∧ Alt n t Q := by
  induction n generalizing t Q with
  | zero => rfl
  | succ n ih =>
    rw [Alt,Alt]
    split
    · exact (exists_congr fun x => ih (!t) (fun ys => Q (x :: ys))).trans exists_and_left
    · exact (forall_congr' fun x => ih (!t) (fun ys => Q (x :: ys))).trans
        (by rw [forall_and,forall_const])

theorem alt_conj_r [Nonempty W] (n : ℕ) (t : Bool) (P : List W → Prop) (q : Prop) :
    Alt n t (fun xs => P xs ∧ q) ↔ Alt n t P ∧ q := by
  simpa only [and_comm] using alt_conj_l n t q P

namespace Formula

/-- Allocate two tracks per binder. A pair restores the starting turn,
so disjoint subformulas can use adjacent blocks in either polarity. -/
def depth : Formula A → ℕ
  | .atom _ _ => 0
  | .neg f => f.depth
  | .conj f g => f.depth + g.depth
  | .ex f => f.depth + 2

theorem alt_split (f : Formula A) (n : ℕ) (t : Bool) (P : List W → Prop) :
    Alt (f.depth+n) t P ↔ Alt f.depth t (fun xs => Alt n t (fun ys => P (xs ++ ys))) := by
  induction f generalizing n P with
  | atom a args => simp [depth,Alt]
  | neg f ih => exact ih _ _
  | conj f g ih jh =>
    rw [depth,Nat.add_assoc,ih,ih]
    apply alt_congr
    intro xs _
    simp only [jh,List.append_assoc]
  | ex f ih =>
    rw [depth,show f.depth+2+n = f.depth+n+2 by omega]
    cases t <;> simp only [Alt,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ↓reduceIte,List.cons_append]
    · exact forall_congr' fun x => exists_congr fun y => ih n (fun zs => P (x :: y :: zs))
    · exact exists_congr fun x => forall_congr' fun y => ih n (fun zs => P (x :: y :: zs))

/-- Insert m ignored tracks immediately after the first k tracks. -/
def skip (k m i : ℕ) : ℕ := if i < k then i else i+m

theorem get_skip (xs ys env : List W) (w : W) (i : ℕ) :
    (xs ++ ys ++ env).getD (skip xs.length ys.length i) w = (xs ++ env).getD i w := by
  simp only [List.getD_eq_getElem?_getD,skip]
  split <;> rename_i hi
  · rw [List.append_assoc,List.getElem?_append_left hi,List.getElem?_append_left hi]
  · rw [List.getElem?_append_right (by simp;omega),
      List.getElem?_append_right (by omega)]
    simp
    rw [show i + ys.length - (xs.length + ys.length) = i - xs.length by omega]

theorem get_shift (xs ys : List W) (w : W) (i : ℕ) :
    (xs ++ ys).getD (xs.length + i) w = ys.getD i w := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

/-- The existential track is the first or second in the pair according to
the starting turn. The body expects it immediately after its own tracks. -/
def bindAt (t : Bool) (k i : ℕ) : ℕ :=
  if i = k then (if t then 0 else 1) else if i < k then i+2 else i+1

theorem get_bindAt (xs env : List W) (x y w : W) (t : Bool) (i : ℕ) :
    (x :: y :: (xs ++ env)).getD (bindAt t xs.length i) w =
      (xs ++ ((if t then x else y) :: env)).getD i w := by
  unfold bindAt
  split <;> rename_i h
  · subst i
    cases t <;> simp
  · split <;> rename_i hi
    · rw [List.getD_cons_succ,List.getD_cons_succ]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
    · obtain ⟨j,hj⟩ : ∃ j, i = xs.length + (j+1) := ⟨i-xs.length-1,by omega⟩
      rw [hj,show xs.length+(j+1)+1 = xs.length+j+2 by omega,List.getD_cons_succ,
        List.getD_cons_succ,get_shift,get_shift,List.getD_cons_succ]

def emit : Formula A → Bool → Matrix A
  | .atom a args, _ => .atom a args
  | .neg f, t => .neg (f.emit (!t))
  | .conj f g, t => .conj ((f.emit t).rename (skip f.depth g.depth))
                            ((g.emit t).rename (fun i => f.depth + i))
  | .ex f, t => (f.emit t).rename (bindAt t f.depth)

def compile (f : Formula A) (d : ℕ) : Matrix A :=
  (f.emit true).rename (skip f.depth (d-f.depth))

theorem emit_correct (f : Formula A) (t : Bool) (D : A → List W → Prop)
    (w : W) (env : List W) :
    f.eval D w env ↔ Alt f.depth t (fun zs => (f.emit t).eval D w (zs ++ env)) := by
  let _ : Nonempty W := ⟨w⟩
  induction f generalizing t env with
  | atom a args => rfl
  | neg f ih =>
    exact (not_congr (ih (!t) env)).trans (alt_not _ _ _)
  | conj f g ih jh =>
    refine (and_congr (ih t env) (jh t env)).trans ?_
    rw [emit,depth,alt_split,← alt_conj_r]
    apply alt_congr
    intro xs hx
    rw [← alt_conj_l]
    apply alt_congr
    intro ys hy
    rw [Matrix.eval]
    symm
    refine and_congr (Matrix.eval_rename _ _ _ _ ?_) (Matrix.eval_rename _ _ _ _ ?_)
    · rw [← hx,← hy]
      exact get_skip xs ys env w
    · rw [← hx,List.append_assoc]
      exact get_shift xs (ys ++ env) w
  | ex f ih =>
    rw [eval,emit,depth]
    have step (x y : W) :
        f.eval D w ((if t then x else y) :: env) ↔
        Alt f.depth t (fun zs =>
          ((f.emit t).rename (bindAt t f.depth)).eval D w (x :: y :: (zs ++ env))) := by
      refine (ih t _).trans ?_
      apply alt_congr
      intro zs hz
      symm
      apply Matrix.eval_rename
      rw [← hz]
      exact get_bindAt zs env x y w t
    cases t <;> simp only [Alt,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ↓reduceIte,List.cons_append] at step ⊢
    · rw [← forall_const W (b := ∃ x, f.eval D w (x :: env))]
      exact forall_congr' fun x => exists_congr (step x)
    · apply exists_congr
      intro x
      exact (forall_const W).symm.trans (forall_congr' (step x))

theorem correct (f : Formula A) (d : ℕ) (hd : f.depth ≤ d) (D : A → List W → Prop)
    (w : W) (env : List W) :
    f.eval D w env ↔ Alt d true (fun zs => (f.compile d).eval D w (zs ++ env)) := by
  let _ : Nonempty W := ⟨w⟩
  rw [emit_correct f true]
  unfold compile
  generalize he : d - f.depth = m
  rw [show d = f.depth+m by omega,alt_split]
  apply alt_congr
  intro xs hx
  rw [← alt_const (W := W) m true ((f.emit true).eval D w (xs ++ env))]
  apply alt_congr
  intro ys hy
  symm
  apply Matrix.eval_rename
  rw [← hx,← hy]
  exact get_skip xs ys env w

def liftIndex (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => ρ i + 1

/-- Pull back free variables, preserving the de Bruijn indices of bound
variables each time a new quantifier is crossed. -/
def pull : Formula A → (ℕ → ℕ) → Formula A
  | .atom a args, ρ => .atom a (args.map ρ)
  | .neg f, ρ => .neg (f.pull ρ)
  | .conj f g, ρ => .conj (f.pull ρ) (g.pull ρ)
  | .ex f, ρ => .ex (f.pull (liftIndex ρ))

@[simp] theorem depth_pull (f : Formula A) (ρ : ℕ → ℕ) :
    (f.pull ρ).depth = f.depth := by
  induction f generalizing ρ <;> simp_all [depth,pull]

theorem pull_eval (f : Formula A) (ρ : ℕ → ℕ) (D : A → List W → Prop)
    (w : W) (env env' : List W) (he : ∀ i, env'.getD (ρ i) w = env.getD i w) :
    (f.pull ρ).eval D w env' ↔ f.eval D w env := by
  induction f generalizing ρ env env' with
  | atom a args => simp only [pull,eval,List.map_map,Function.comp_def,he]
  | neg f ih => exact not_congr (ih _ _ _ he)
  | conj f g ih jh => exact and_congr (ih _ _ _ he) (jh _ _ _ he)
  | ex f ih =>
    rw [pull,eval,eval]
    apply exists_congr
    intro x
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact he i

end Formula

def Matrix.toName (e : A × List ℕ → ℕ) : Matrix A → Product.Name
  | .atom a args => .app (e (a,args)) []
  | .neg p => .app 0 [p.toName e]
  | .conj p q => .app 0 [p.toName e,q.toName e]

theorem Matrix.injective_toName {e : A × List ℕ → ℕ} (he : Function.Injective e) :
    Function.Injective (Matrix.toName e) := by
  intro x
  induction x with
  | atom a args =>
    intro y h
    cases y <;> simp [toName] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (he h)
    rfl
  | neg p ih =>
    intro y h
    cases y <;> simp [toName] at h
    exact congrArg Matrix.neg (ih h)
  | conj p q ih jh =>
    intro y h
    cases y <;> simp [toName] at h
    exact congrArg₂ Matrix.conj (ih h.1) (jh h.2)

instance [Countable A] : Countable (Matrix A) := by
  obtain ⟨e,he⟩ := (countable_iff_exists_injective (A × List ℕ)).mp inferInstance
  exact (Matrix.injective_toName he).countable

end Replay.Logic
