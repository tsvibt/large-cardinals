module

public import Cardinals.FourthMark.Common

/-! Run a uniformly bounded collection of trees with adaptive replies along U. -/

@[expose] public section
noncomputable section
namespace Cardinals.FourthMark
open Filter

theorem Tree.raise {X Y : Type} [DecidableEq X] {P : X → Prop}
    {Q : Finset X → (X → Y) → Prop} {K f b c}
    (t : Tree P Q K f b) (le : b ≤ c) : Nonempty (Tree P Q K f c) := by
  cases t with
  | leaf h => exact ⟨.leaf h⟩
  | ask x a e l w => exact ⟨.ask x a e (lt_of_lt_of_le l le) w⟩

theorem Tree.split {X Y : Type} [DecidableEq X] {P : X → Prop}
    {Q : Finset X → (X → Y) → Prop} {K f b}
    (t : Nonempty (Tree P Q K f b)) :
    Q K f ∨ ∃ x, P x ∧ 0 < b ∧ ∀ y : Y,
      Nonempty (Tree P Q (insert x K) (Function.update f x y) (b-1)) := by
  obtain ⟨t⟩ := t
  cases t with
  | leaf h => exact .inl h
  | ask x a _ l w => exact .inr ⟨x,a,by omega,fun y => (w y).raise (by omega)⟩

theorem choose_stream {X : ℕ → Type} (defaultVal : ∀ i, X i) {P : ∀ i, X i → Prop}
    (e : ∀ᶠ i in U, ∃ x, P i x) : ∃ p : ∀ i, X i, ∀ᶠ i in U, P i (p i) := by
  classical
  refine ⟨fun i => if h : ∃ x, P i x then Classical.choose h else defaultVal i, ?_⟩
  exact e.mono fun i hi => by dsimp only; rw [dite_eq_left hi]; exact Classical.choose_spec hi

namespace Series
variable {k : ℕ} {s : Bool} (B : Series k s)

def base : B.Reply := fun i => Classical.choice (col_nonempty B.hk (B.hn i))

def Running (K : B.Known) (f : B.Table) (b : ℕ) :=
  ∀ᶠ i in U, Nonempty (Tree (Legal (B.fam i) (B.strat i)) (Hit (B.fam i)) (K i) (f i) b)

variable {B}

/-- If the root is already a leaf on a large set, keep it there.
Otherwise query a stream of roots and descend one level on a large set. -/
theorem run (A : B.Policy) (b : ℕ) (K : B.Known) (f : B.Table)
    (trees : B.Running K f b) (stable : Stable A K f) :
    ∃ a h, k ≤ a ∧ a < h ∧ ∀ᶠ i in U, h ≤ B.dim i ∧
      ∃ L g, Hit (B.fam i) L g ∧ Ready (B.fam i) (B.strat i) a h L g := by
  induction b using Nat.strong_induction_on generalizing K f with
  | ind b ih =>
    have alt := Eventually.mono trees fun _ t => Tree.split t
    rcases Ultrafilter.eventually_or.mp alt with leaves | queries
    · obtain ⟨a,h,ka,ah,e⟩ := (stable.1.both (common_const leaves)).choose k B.dim B.big
      exact ⟨a,h,ka,ah,e.mono fun i z => ⟨z.1,K i,f i,z.2.2,z.2.1⟩⟩
    obtain ⟨p,hp⟩ := choose_stream (fun i => (fun _ _ => false, B.base i)) queries
    have valid : B.Valid p := hp.mono fun _ t => t.1
    obtain ⟨_,_,pos,_⟩ := hp.exists
    exact ih (b-1) (by omega) _ _ (hp.mono fun i t => t.2.2 (A.ans p i)) (stable.step valid)

theorem simultaneous_at (A : B.Policy) (rich : ∀ i, Rich (B.fam i)) :
    ∃ a h, k ≤ a ∧ a < h ∧ ∀ᶠ i in U, h ≤ B.dim i ∧
      ∃ D ∈ B.fam i, Pass 4 (B.fam i) D a h := by
  let f : B.Table := fun i _ => B.base i
  have trees : B.Running (fun _ => ∅) f (k^2) :=
    Eventually.of_forall fun i => (rich i).tree B.hk (B.hn i) (B.strat i) (f i)
  have stable : Stable A (fun _ => ∅) f := by
    constructor
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        Eventually.of_forall fun _ => by simp [Ready]
    · exact fun _ _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        Eventually.of_forall fun _ => by simp [Linked]
  obtain ⟨a,h,ka,ah,e⟩ := run A _ _ _ trees stable
  refine ⟨a,h,ka,ah,e.mono ?_⟩
  rintro i ⟨hn,L,g,hit,r⟩
  exact ⟨hn,hit.pass r⟩

theorem simultaneous (A : B.Policy) (rich : ∀ i, Rich (B.fam i)) :
    ∃ a h, k ≤ a ∧ a < h ∧ ∀ᶠ i in U, h ≤ B.dim i ∧ Success (B.fam i) := by
  obtain ⟨a,h,ka,ah,e⟩ := simultaneous_at A rich
  refine ⟨a,h,ka,ah,e.mono ?_⟩
  rintro i ⟨hn,D,mem,pass⟩
  exact ⟨hn,D,mem,a,h,ka,ah,hn,pass⟩

end Series
end Cardinals.FourthMark
