module
public import Replay.ClosedGame

@[expose] public section

/-! Determinacy for a homogeneous representation on the binary game tree.
See D. A. Martin, Determinacy of Infinitely Long Games, Theorem 4.3.5.
Only the sets of measure one at II's decisions are needed. -/
set_option autoImplicit false
namespace Replay.Hom
open Filter ClosedGame

def Causal (a : Bool) (r : Stream → Stream) : Prop :=
  ∀ x y n, (∀ i, i < obs a n → x i = y i) → r x n = r y n

def extendWord {n : ℕ} (w : Word n) : Stream :=
  fun i => if h : i < n then w ⟨i,h⟩ else false

theorem realize {a : Bool} {r : Stream → Stream} (h : Causal a r) :
    ∃ p : Strategy, p.side = a ∧ p.reply = r := by
  refine ⟨⟨a,fun j w => r (extendWord w) j⟩,rfl,?_⟩
  funext x n
  change r (extendWord (initial x (obs a n))) n = r x n
  apply h
  intro i hi
  simp only [extendWord,dite_eq_left hi,initial]

theorem determines_iff (D : Stream → Stream → Prop) :
    Determines D ↔ (∃ r, Causal true r ∧ ∀ y, D (r y) y) ∨
      (∃ r, Causal false r ∧ ∀ x, ¬D x (r x)) := by
  constructor
  · rintro ⟨p,h⟩
    have hc : Causal p.side p.reply := by
      intro x y n e
      have eq : initial x (obs p.side n) = initial y (obs p.side n) :=
        funext fun i => e i.val i.isLt
      exact congrArg (p.act n) eq
    cases he : p.side with
    | false =>
      right
      rw [he] at hc
      exact ⟨p.reply,hc,fun x => by simpa [he] using h x⟩
    | true =>
      left
      rw [he] at hc
      exact ⟨p.reply,hc,fun y => by simpa [he] using h y⟩
  rintro (⟨r,h,w⟩|⟨r,h,w⟩)
  · obtain ⟨p,hp,e⟩ := realize h
    exact ⟨p,fun y => by simp [hp,e,w y]⟩
  · obtain ⟨p,hp,e⟩ := realize h
    exact ⟨p,fun x => by simp [hp,e,w x]⟩

variable {Y : Type}

def pairRun (x : Stream) (z : ℕ → Y) (i : ℕ) : Bool × Y := (x i,z i)

theorem zip_past (x : Stream) (z : ℕ → Y) (n : ℕ) :
    (past x n).zip (past z n) = past (pairRun x z) n := by
  induction n generalizing x z with
  | zero => rfl
  | succ n ih =>
    exact congrArg (List.cons (x 0,z 0)) (ih (fun i => x (i+1)) (fun i => z (i+1)))

/-- A measure can be viewed on all lists by pushing it forward from
the level in question. The second history is one bit shorter than the
first. The simultaneous choice in lift is along a single public play. -/
structure Tree (Y : Type) (D : Stream → Stream → Prop) where
  safe : List (Bool × Y) → List Bool → Prop
  measure : List Bool → List Bool → Ultrafilter (List Y)
  project : ∀ (v : ℕ → Bool × Y) (y : Stream),
    (∀ n, safe (past v n) (past y n)) → D (fun i => (v i).1) y
  lift : ∀ (x y : Stream), D x y → ∀ E : ℕ → List Y → Prop,
    (∀ n, ∀ᶠ w in (measure (past x (n+1)) (past y n)).toFilter, E n w) →
    ∃ z : ℕ → Y, (∀ n, safe (past (pairRun x z) n) (past y n)) ∧
      ∀ n, E n (past z (n+1))

/-- Ultrafilter choice of one bit. This is the only use of the size
of the public reply alphabet. -/
theorem vote {V : Type} (μ : Ultrafilter V) (f : V → Bool) :
    ∃ b, ∀ᶠ w in μ.toFilter, f w = b := by
  by_cases h : ∀ᶠ w in μ.toFilter, f w = true
  · exact ⟨true,h⟩
  have hn : ∀ᶠ w in μ.toFilter, ¬f w = true := Ultrafilter.eventually_not.mpr h
  exact ⟨false,hn.mono fun _ hw => Bool.eq_false_iff.mpr hw⟩

variable {D : Stream → Stream → Prop}

theorem Tree.erase (T : Tree Y D) (f : List (Bool × Y) → Bool)
    (block : ∀ v : ℕ → Bool × Y, ∃ n, ¬T.safe (past v n) (past (reply f v) n)) :
    ∃ r, Causal false r ∧ ∀ x, ¬D x (r x) := by
  have pick (xs ys : List Bool) :
      ∃ b, ∀ᶠ w in (T.measure xs ys).toFilter, f (xs.zip w) = b :=
    vote (T.measure xs ys) (fun w => f (xs.zip w))
  obtain ⟨g,hg⟩ := Classical.skolem.mp (fun xs => Classical.skolem.mp (pick xs))
  let step := fun (ys xs : List Bool) (a : Bool) => g (xs ++ [a]) ys
  let r : Stream → Stream := run step
  refine ⟨r,?_,?_⟩
  · intro x y n e
    change ∀ i, i < n+1 → x i = y i at e
    have e' : ∀ i, i < n → x i = y i := fun i hi => e i (Nat.lt_succ_of_lt hi)
    change step (state step x n) (past x n) (x n) =
      step (state step y n) (past y n) (y n)
    rw [state_eq step e',past_eq e',e n (Nat.lt_succ_self n)]
  intro x hx
  let E := fun n w => f ((past x (n+1)).zip w) = r x n
  have large (n : ℕ) :
      ∀ᶠ w in (T.measure (past x (n+1)) (past (r x) n)).toFilter, E n w := by
    have eq : r x n = g (past x (n+1)) (past (r x) n) := by
      rw [snoc]
      exact congrArg (g (past x n ++ [x n])) (transcript step x n).symm
    unfold E
    rw [eq]
    exact hg _ _
  obtain ⟨z,hz,he⟩ := T.lift x (r x) hx E large
  have same : reply f (pairRun x z) = r x := by
    funext n
    simpa only [E,zip_past,reply] using he n
  obtain ⟨n,hn⟩ := block (pairRun x z)
  rw [same] at hn
  exact hn (hz n)

/-- Homogeneous determinacy specialized to alternating bits. -/
theorem Tree.determined [Nonempty Y] (T : Tree Y D) : Determines D := by
  apply (determines_iff D).mpr
  rcases closed T.safe with ⟨f,hc,hw⟩|⟨f,hf⟩
  · left
    exact ⟨fun y i => (f y i).1,
      fun x y n h => congrArg Prod.fst (hc x y n h),
      fun y => T.project (f y) y (hw y)⟩
  exact .inr (T.erase f hf)

def Represented (D : Stream → Stream → Prop) : Prop :=
  ∃ Y : Type, Nonempty Y ∧ Nonempty (Tree Y D)

theorem Represented.determined (h : Represented D) : Determines D := by
  obtain ⟨Y,hy,⟨T⟩⟩ := h
  let _ : Nonempty Y := hy
  exact T.determined

end Replay.Hom
