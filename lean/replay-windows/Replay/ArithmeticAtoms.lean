module
public import Replay.Syntax
public import Replay.Certificate

@[expose] public section

/-! Uniform arithmetic syntax for a verifier's numerical tests.
All inputs are terms in the same free variables. The depth is fixed
when the expressions are built and no host parameters are used. -/
set_option autoImplicit false
namespace Replay.Host.Arith
variable {X : Type} [LinearOrder X] {R : Probe X}
  (B : Binary R) (c : Empty → X) (ρ : ℕ → X)

def recordEval (s : Record (Tm Empty)) : Record X :=
  ⟨Tm.eval B c ρ s.time,Tm.eval B c ρ s.book,Tm.eval B c ρ s.saves,Tm.eval B c ρ s.rows⟩

def recordUp (s : Record (Tm Empty)) : Record (Tm Empty) :=
  ⟨s.time.up,s.book.up,s.saves.up,s.rows.up⟩

@[simp] theorem eval_record_up (x : X) (s : Record (Tm Empty)) :
    recordEval B c (push x ρ) (recordUp s) = recordEval B c ρ s := by
  simp only [recordEval,recordUp,Tm.eval_up]

@[simp] theorem eval_list_up (x : X) (zs : List (Tm Empty)) :
    (zs.map Tm.up).map (Tm.eval B c (push x ρ)) = zs.map (Tm.eval B c ρ) := by
  simp only [List.map_map,Function.comp_def,Tm.eval_up]

def num : ℕ → Tm Empty
  | 0 => .zero
  | m+1 => .next (num m)

@[simp] theorem eval_num (m : ℕ) : Tm.eval B c ρ (num m) = Format.num R m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg R.ops.next ih

def pair (x y : Tm Empty) : Tm Empty :=
  .add (.mul (.add x y) (.add x y)) x

@[simp] theorem eval_pair (x y : Tm Empty) :
    Tm.eval B c ρ (pair x y) = R.pair (Tm.eval B c ρ x) (Tm.eval B c ρ y) := rfl

def pack (xs : List (Tm Empty)) : Tm Empty := xs.foldr pair .zero

@[simp] theorem eval_pack (xs : List (Tm Empty)) :
    Tm.eval B c ρ (pack xs) = R.pack (xs.map (Tm.eval B c ρ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (eval_pair B c ρ x (pack xs)).trans (congrArg (R.pair _) ih)

def index (t : Tm Empty) (xs : List (Tm Empty)) : Tm Empty :=
  pack (t :: xs.map (fun x => Tm.key x (.next t)))

@[simp] theorem eval_index (t : Tm Empty) (xs : List (Tm Empty)) :
    Tm.eval B c ρ (index t xs) = B.index (Tm.eval B c ρ t) (xs.map (Tm.eval B c ρ)) := by
  simp only [index,Binary.index,eval_pack,List.map_cons,List.map_map,Function.comp_def,Tm.eval]

def old (x y : Tm Empty) : Fm Empty :=
  .all (.imp (.bit true x.up (.var 0)) (.bit true y.up (.var 0)))

@[simp] theorem eval_old (x y : Tm Empty) :
    Fm.eval B c ρ (old x y) ↔ Format.old R (Tm.eval B c ρ x) (Tm.eval B c ρ y) := by
  simp only [old,Format.old,Fm.eval,Tm.eval,Tm.eval_up,push]

def ticket (_d : ℕ) (_N cap b p a : Tm Empty) : Fm Empty :=
  .bit true b (pair (.key p cap) (.key a cap))

@[simp] theorem eval_ticket (d : ℕ) (N cap b p a : Tm Empty) :
    Fm.eval B c ρ (ticket d N cap b p a) ↔
      (Format.mk (B := B) (Tm.eval B c ρ N) (Tm.eval B c ρ cap) d).ticket
        (Tm.eval B c ρ b) (Tm.eval B c ρ p) (Tm.eval B c ρ a) := Iff.rfl

def saved (_d : ℕ) (N cap S p a w : Tm Empty) (zs : List (Tm Empty)) : Fm Empty :=
  .bit true S (pack (num zs.length :: .key p cap :: .key a cap :: .key w N ::
    zs.map (fun z => Tm.key z N)))

@[simp] theorem eval_saved (d : ℕ) (N cap S p a w : Tm Empty) (zs : List (Tm Empty)) :
    Fm.eval B c ρ (saved d N cap S p a w zs) ↔
      (Format.mk (B := B) (Tm.eval B c ρ N) (Tm.eval B c ρ cap) d).saved
        (Tm.eval B c ρ S) (Tm.eval B c ρ p) (Tm.eval B c ρ a) (Tm.eval B c ρ w)
          (zs.map (Tm.eval B c ρ)) := by
  simp only [saved,Format.saved,Fm.eval,eval_pack,List.map_cons,List.map_map,
    List.length_map,Function.comp_def,eval_num,Tm.eval]

def row (_d : ℕ) (N _cap r a u : Tm Empty) : Fm Empty :=
  .bit true r (pair (.key a (.next .zero)) (.key u N))

@[simp] theorem eval_row (d : ℕ) (N cap r a u : Tm Empty) :
    Fm.eval B c ρ (row d N cap r a u) ↔
      (Format.mk (B := B) (Tm.eval B c ρ N) (Tm.eval B c ρ cap) d).row
        (Tm.eval B c ρ r) (Tm.eval B c ρ a) (Tm.eval B c ρ u) := Iff.rfl

def marked (_d : ℕ) (N cap V k : Tm Empty) (s : Record (Tm Empty)) : Fm Empty :=
  .bit true V (pack [N,cap,k,s.time,s.book,s.saves,s.rows])

@[simp] theorem eval_marked (d : ℕ) (N cap V k : Tm Empty) (s : Record (Tm Empty)) :
    Fm.eval B c ρ (marked d N cap V k s) ↔
      (Format.mk (B := B) (Tm.eval B c ρ N) (Tm.eval B c ρ cap) d).marked
        (Tm.eval B c ρ V) (Tm.eval B c ρ k) (recordEval B c ρ s) := Iff.rfl

def flash (u m t : Tm Empty) : Fm Empty :=
  .ex (.conj (.neg (.lt (.var 0) m.up))
    (.conj (.lt (.var 0) t.up) (.bit true u.up (.var 0))))

@[simp] theorem eval_flash (u m t : Tm Empty) :
    Fm.eval B c ρ (flash u m t) ↔
      Lower.Flash R.digit (Tm.eval B c ρ u) (Tm.eval B c ρ m) (Tm.eval B c ρ t) := by
  simp only [flash,Lower.Flash,Fm.eval,Tm.eval,Tm.eval_up,push,not_lt]

def inspect (d : ℕ) (N cap : Tm Empty) (s : Record (Tm Empty)) (t : Tm Empty) : Fm Empty :=
  let seen := flash (.var 0) s.time.up.up t.up.up
  let side := Fm.bit (P := Empty) true (.var 1) .zero
  .conj (.lt s.time t) (.conj (.neg (.lt N t))
    (.all (.all (.imp (row d N.up.up cap.up.up s.rows.up.up (.var 1) (.var 0))
      (.conj (.imp seen side) (.imp side seen))))))

@[simp] theorem eval_inspect (d : ℕ) (N cap : Tm Empty) (s : Record (Tm Empty)) (t : Tm Empty) :
    Fm.eval B c ρ (inspect d N cap s t) ↔
      (Format.mk (B := B) (Tm.eval B c ρ N) (Tm.eval B c ρ cap) d).inspect
        (recordEval B c ρ s) (Tm.eval B c ρ t) := by
  simp only [inspect,Format.inspect,recordEval,Fm.eval,Tm.eval,Tm.eval_up,push,not_lt,
    eval_row,eval_flash,iff_iff_implies_and_implies]

/-- In each of the two possible polarities both the strategy address
and the order of the input words are fixed. -/
def outputFor (b : Bool) (N p a w : Tm Empty) (zs : List (Tm Empty)) (v u : Tm Empty) :
    Fm Empty :=
  let t := Tm.var (P := Empty) 0
  let x := if b then v else w
  let y := if b then w else v
  .conj (.all (.imp (.lt t N.up)
      (.same v.up a.up t (.key w.up (if b then t else .next t)))))
    (.all (.imp (.lt t N.up)
      (.same u.up p.up t (index t (x.up :: y.up :: zs.map Tm.up)))))

def output (_d : ℕ) (N _cap p a w : Tm Empty) (zs : List (Tm Empty)) (v u : Tm Empty) :
    Fm Empty :=
  .conj (.imp (.bit true a .zero) (outputFor true N p a w zs v u))
    (.imp (.bit false a .zero) (outputFor false N p a w zs v u))

@[simp] theorem eval_output (d : ℕ) (N cap p a w : Tm Empty) (zs : List (Tm Empty))
    (v u : Tm Empty) :
    Fm.eval B c ρ (output d N cap p a w zs v u) ↔
      (Format.mk (B := B) (Tm.eval B c ρ N) (Tm.eval B c ρ cap) d).output
        (Tm.eval B c ρ p) (Tm.eval B c ρ a) (Tm.eval B c ρ w) (zs.map (Tm.eval B c ρ))
        (Tm.eval B c ρ v) (Tm.eval B c ρ u) := by
  cases h : R.digit (Tm.eval B c ρ a) R.ops.base <;>
    simp only [output,outputFor,Format.output,Binary.move,Fm.eval,Tm.eval,Tm.eval_up,push,h,
      eval_index,List.map_cons,eval_list_up,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      true_implies,false_implies,and_true,true_and]

/-- The two universally bound words are followed by witnesses for the
cut, book and rows. The save field is passed on unchanged. -/
def finish (d : ℕ) (N cap V k : Tm Empty) (s : Record (Tm Empty))
    (P A p a w : Tm Empty) (zs : List (Tm Empty)) (S : Tm Empty) : Fm Empty :=
  let out := output d N.up.up cap.up.up p.up.up a.up.up w.up.up
    ((zs.map Tm.up).map Tm.up) (.var 1) (.var 0)
  let n := N.up.up.up.up.up
  let c := cap.up.up.up.up.up
  let rec' := recordUp (recordUp (recordUp (recordUp (recordUp s))))
  let mark := marked d n c V.up.up.up.up.up k.up.up.up.up.up
    ⟨.var 2,.var 1,S.up.up.up.up.up,.var 0⟩
  let close := Fm.conj (inspect d n c rec' (.var 2))
    (.conj (old rec'.book (.var 1))
      (.conj (ticket d n c (.var 1) P.up.up.up.up.up A.up.up.up.up.up)
        (.conj (old rec'.rows (.var 0))
          (.conj (row d n c (.var 0) a.up.up.up.up.up (.var 3)) mark))))
  .all (.all (.imp out (.ex (.ex (.ex close)))))

@[simp] theorem eval_finish (d : ℕ) (N cap V k : Tm Empty) (s : Record (Tm Empty))
    (P A p a w : Tm Empty) (zs : List (Tm Empty)) (S : Tm Empty) :
    Fm.eval B c ρ (finish d N cap V k s P A p a w zs S) ↔
      (Format.mk (B := B) (Tm.eval B c ρ N) (Tm.eval B c ρ cap) d).finish
        (Tm.eval B c ρ V) (Tm.eval B c ρ k) (recordEval B c ρ s)
        (Tm.eval B c ρ P) (Tm.eval B c ρ A) (Tm.eval B c ρ p) (Tm.eval B c ρ a)
        (Tm.eval B c ρ w) (zs.map (Tm.eval B c ρ)) (Tm.eval B c ρ S) := by
  simp only [finish,Format.finish,Fm.eval,Tm.eval,Tm.eval_up,push,recordEval,recordUp,
    eval_list_up,eval_output,eval_inspect,eval_old,eval_ticket,eval_row,eval_marked]

end Replay.Host.Arith
