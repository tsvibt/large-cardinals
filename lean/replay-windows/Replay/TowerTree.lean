module
public import Replay.Homogeneous

@[expose] public section

/-! From countably complete systems to closed auxiliary games.
The accepting condition of a tower is simultaneous lifting alone.
The tree is constructed here, including at rejected public plays. -/
set_option autoImplicit false
namespace Replay.Hom
open ClosedGame Filter

variable {V Y : Type}

def Intersects (I : Type) (μ : Ultrafilter V) : Prop :=
  ∀ E : I → V → Prop, (∀ i, ∀ᶠ w in μ.toFilter, E i w) →
    ∀ᶠ w in μ.toFilter, ∀ i, E i w

/-- A function into Cantor space is constant almost everywhere.
Intersect the winning sides of the coordinate votes. -/
theorem constant_stream {μ : Ultrafilter V} (h : Intersects ℕ μ) (f : V → Stream) :
    ∃ x, ∀ᶠ w in μ.toFilter, f w = x := by
  obtain ⟨x,hx⟩ := Classical.skolem.mp (fun i => vote μ (fun w => f w i))
  exact ⟨x,(h (fun i w => f w i = x i) hx).mono (fun _ hw => funext hw)⟩

theorem intersect_streams {μ : Ultrafilter V} (h : Intersects ℕ μ) :
    Intersects Stream μ := by
  intro E he
  have pick (w : V) : ∃ x, E x w → ∀ y, E y w := by
    by_cases hw : ∀ y, E y w
    · exact ⟨fun _ => false,fun _ => hw⟩
    obtain ⟨x,hx⟩ := not_forall.mp hw
    exact ⟨x,fun e => (hx e).elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp pick
  obtain ⟨x,hx⟩ := constant_stream h f
  exact (hx.and (he x)).mono fun w hw => hf w (by rw [hw.1]; exact hw.2)

/-- The quantifiers range over sequences of sets of full measure,
with one set at each nonempty level of the tower. -/
def Lifts (μ : ℕ → Ultrafilter (List Y)) : Prop :=
  ∀ E : ℕ → List Y → Prop, (∀ n, ∀ᶠ w in (μ n).toFilter, E n w) →
    ∃ z : ℕ → Y, ∀ n, E n (past z (n+1))

def TowerLaws (I : Type) (μ : ℕ → Ultrafilter (List Y)) : Prop :=
  (∀ n, ∀ᶠ w in (μ n).toFilter, w.length = n+1) ∧
  (∀ n, Intersects ℕ (μ n)) ∧ (∀ n, Intersects I (μ n)) ∧
  ∀ i n, i ≤ n → ∀ E : List Y → Prop,
    (∀ᶠ w in (μ i).toFilter, E w) ↔
    (∀ᶠ w in (μ n).toFilter, E (w.take (i+1)))

theorem past_length {A : Type} (u : ℕ → A) (n : ℕ) : (past u n).length = n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (fun i => u (i+1)))

theorem past_map {A B : Type} (f : A → B) (u : ℕ → A) (n : ℕ) :
    (past u n).map f = past (fun i => f (u i)) n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons (f (u 0))) (ih (fun i => u (i+1)))

theorem past_take {A : Type} (u : ℕ → A) {i n : ℕ} (h : i ≤ n) :
    (past u n).take i = past u i := by
  induction i generalizing u n with
  | zero => rfl
  | succ i ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ h).elim
    | succ n =>
      exact congrArg (List.cons (u 0)) (ih (fun j => u (j+1)) (n := n) (Nat.le_of_succ_le_succ h))

abbrev Measures (Y : Type) := List Bool → List Bool → Ultrafilter (List Y)

def along (μ : Measures Y) (x y : Stream) (n : ℕ) :=
  μ (past x (n+1)) (past y n)

/-- Choose a test family for each public play. On a negative play
it has no branch. On a positive play it imposes no extra conditions. -/
theorem obstructions (μ : Measures Y) :
    ∃ F : Stream → Stream → ℕ → List Y → Prop, ∀ x y,
      (∀ n, ∀ᶠ w in (along μ x y n).toFilter, F x y n w) ∧
      ((∃ z : ℕ → Y, ∀ n, F x y n (past z (n+1))) → Lifts (along μ x y)) := by
  have pick (x y : Stream) : ∃ E : ℕ → List Y → Prop,
      (∀ n, ∀ᶠ w in (along μ x y n).toFilter, E n w) ∧
      ((∃ z : ℕ → Y, ∀ n, E n (past z (n+1))) → Lifts (along μ x y)) := by
    by_cases h : Lifts (along μ x y)
    · exact ⟨fun _ _ => True,fun _ => Eventually.of_forall (fun _ => trivial),fun _ => h⟩
    unfold Lifts at h
    obtain ⟨E,he⟩ := not_forall.mp h
    obtain ⟨big,bad⟩ := not_imp.mp he
    exact ⟨E,big,fun z => (bad z).elim⟩
  exact Classical.skolem.mp (fun x => Classical.skolem.mp (pick x))

/-- At level n, keep all tests belonging to plays extending these
two odd-position prefixes. This intersection is still measure one. -/
def retain (F : Stream → Stream → ℕ → List Y → Prop)
    (xs ys : List Bool) (n : ℕ) (w : List Y) : Prop :=
  ∀ x y, past x (n+1) = xs → past y n = ys → F x y n w

theorem retained {μ : Measures Y} {F : Stream → Stream → ℕ → List Y → Prop}
    (hF : ∀ x y n, ∀ᶠ w in (along μ x y n).toFilter, F x y n w)
    (x y : Stream) (n : ℕ) (cc : Intersects ℕ (along μ x y n)) :
    ∀ᶠ w in (along μ x y n).toFilter, retain F (past x (n+1)) (past y n) n w := by
  unfold retain
  refine intersect_streams cc (fun a w =>
    ∀ b, past a (n+1) = past x (n+1) → past b n = past y n → F a b n w) ?_
  intro a
  refine intersect_streams cc (fun b w =>
    past a (n+1) = past x (n+1) → past b n = past y n → F a b n w) ?_
  intro b
  by_cases ha : past a (n+1) = past x (n+1)
  · by_cases hb : past b n = past y n
    · have e : along μ a b n = along μ x y n := by unfold along; rw [ha,hb]
      rw [← e]
      exact (hF a b n).mono fun _ hw _ _ => hw
    exact Eventually.of_forall fun _ _ e => (hb e).elim
  exact Eventually.of_forall fun _ e => (ha e).elim

/-- Woodin's tree extraction for two bit streams. The last response
is discarded before testing the node. No coherence or support
assumption is needed for this implication. -/
theorem tree_of_tower (μ : Measures Y)
    (cc : ∀ x y n, Intersects ℕ (along μ x y n)) :
    Nonempty (Tree Y (fun x y => Lifts (along μ x y))) := by
  obtain ⟨F,hF⟩ := obstructions μ
  let safe := fun (s : List (Bool × Y)) (t : List Bool) =>
    ∀ n, s.length = n+1 → retain F (s.map Prod.fst) (t.take n) n (s.map Prod.snd)
  have test (v : ℕ → Bool × Y) (y : Stream) (n : ℕ) :
      safe (past v (n+1)) (past y (n+1)) ↔
      retain F (past (fun i => (v i).1) (n+1)) (past y n) n (past (fun i => (v i).2) (n+1)) := by
    unfold safe
    rw [past_length,past_map,past_map]
    constructor
    · intro h
      have hn := h n rfl
      rwa [past_take y (Nat.le_succ n)] at hn
    intro h j e
    have ej := Nat.succ.inj e
    subst j
    rwa [past_take y (Nat.le_succ n)]
  refine ⟨⟨safe,μ,?_,?_⟩⟩
  · intro v y h
    apply (hF (fun i => (v i).1) y).2
    exact ⟨fun i => (v i).2,fun n =>
      (test v y n).mp (h (n+1)) (fun i => (v i).1) y rfl rfl⟩
  intro x y h E he
  let G := fun n w => retain F (past x (n+1)) (past y n) n w ∧ E n w
  obtain ⟨z,hz⟩ := h G (fun n =>
    (retained (μ := μ) (F := F) (fun a b => (hF a b).1) x y n (cc x y n)).and (he n))
  refine ⟨z,?_,fun n => (hz n).2⟩
  intro n
  cases n with
  | zero => exact fun j hj => (Nat.succ_ne_zero j hj.symm).elim
  | succ n => exact (test (pairRun x z) y n).mpr (hz n).1

end Replay.Hom
