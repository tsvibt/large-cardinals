module

public import Cardinals.Deletion.Chain

/-! Exact mark enumeration, pruning and the standard-natural implications. -/

@[expose] public section

namespace Cardinals.Deletion

/-- Increasing enumeration with no extra points. -/
def Exactly (n : Nat) (P : Nat → Prop) : Prop :=
  ∃ m : Nat → Nat, (∀ x, P x ↔ ∃ i, i < n ∧ m i = x) ∧
    ∀ i j, i < j → j < n → m i < m j

theorem Exactly.many {n t : Nat} {P : Nat → Prop} (e : Exactly n P)
    (le : t ≤ n) : Many t P := by
  obtain ⟨m, hem, inc⟩ := e
  exact ⟨m, fun i hi => (hem _).mpr ⟨i, by omega, rfl⟩,
    fun i j lt hj => inc i j lt (by omega)⟩

def count (r h : Nat) := (r + 2 - h % 2) / 2

namespace Family

def Marks (S : Family) (r : Nat) (q : Nat → Nat) (x : Nat) : Prop :=
  ∃ i, i ≤ r ∧ depth S (q i) % 2 = 0 ∧ q i = x

variable {S : Family} {N r k : Nat} {q : Nat → Nat}

namespace Chain

theorem enumerate (ch : Chain S N r q) :
    Exactly (count r (depth S (q 0))) (Marks S r q) := by
  let h := depth S (q 0)
  let ix := fun i => 2*i + h % 2
  have bound : ∀ i, i < count r h → ix i ≤ r := by
    unfold ix count
    omega
  change Exactly (count r h) _
  refine ⟨fun i => q (ix i), fun x => ?_, fun i j lt hj =>
    ch.strict (by unfold ix; omega) (bound j hj)⟩
  constructor
  · rintro ⟨i, hi, even, eq⟩
    rw [ch.heights i hi] at even
    change (h+i) % 2 = 0 at even
    have e : ix (i/2) = i := by unfold ix; omega
    exact ⟨i/2, by unfold count; omega, (congrArg q e).trans eq⟩
  · rintro ⟨i, hi, eq⟩
    refine ⟨ix i, bound i hi, ?_, eq⟩
    rw [ch.heights _ (bound i hi)]
    change (h + ix i) % 2 = 0
    unfold ix
    omega

theorem separates (ch : Chain S N r q) : System.Separates (Marks S r q) (color S) := by
  rintro _ _ ⟨i, hi, ei, rfl⟩ ⟨j, hj, ej, rfl⟩ eq
  unfold color at eq
  have a := ch.heights i hi
  have b := ch.heights j hj
  have : i = j := by omega
  rw [this]

/-- In fact every ordered pair of marks works, even for all ambient
critical points below the first mark. -/
theorem supply (ch : Chain S N r q) (V : Valid S N) {b t a : Nat}
    (mb : Marks S r q b) (mt : Marks S r q t) (bt : b < t) (ab : a < b) :
    ∃ f, (jumps S N).label f ∧ c S f = a ∧ d S f = b ∧ f < t := by
  obtain ⟨i, hi, ei, rfl⟩ := mb
  obtain ⟨j, hj, ej, rfl⟩ := mt
  have lt : i < j := by
    by_cases h : j < i
    · have := ch.strict h hi
      omega
    by_cases e : i = j
    · subst i; omega
    omega
  have a₁ := ch.heights i hi
  have a₂ := ch.heights j hj
  have gap : i+1 < j := by omega
  obtain ⟨f, le, tr⟩ := (ch.step i (by omega)).supply a ab
  have hf := Nat.le_trans le (ch.bounds (i+1) (by omega)).2
  obtain ⟨ca, good, _⟩ := tr.good (V f hf).1 ab
  exact ⟨f, ⟨hf, good, by rw [tr.1]; exact ei⟩, ca, tr.1,
    Nat.lt_of_le_of_lt le (ch.strict gap hj)⟩

/-- A concrete subsystem, using exactly the even-depth marks as roots.
No relabeling, new points or new endpoints are needed. -/
theorem prune (ch : Chain S N r q) (V : Valid S N) :
    let J := (jumps S N).cut (Marks S r q)
    J.Strong ((r+1)/2) ∧ J.Root = Marks S r q ∧
      Exactly (count r (depth S (q 0))) J.Root := by
  have sub : ∀ x, Marks S r q x → (jumps S N).point x := by
    rintro _ ⟨i, hi, _, rfl⟩
    exact (ch.bounds i hi).2
  have many : Many ((r+1)/2) (Marks S r q) :=
    ch.enumerate.many (by unfold count; omega)
  obtain ⟨w, roots, strict⟩ := System.prune V.laws sub V.invariant ch.separates many
    (fun _ _ p _ _ lt => ch.supply V p.1 p.2.1 p.2.2.1 lt)
  exact ⟨⟨w, strict, fun _ _ => rfl⟩, roots, roots.symm ▸ ch.enumerate⟩

end Chain

theorem finiteReduction (V : Valid S N) (surv : Survives S N r k) :
    ∃ J : System, J.Strong ((r+1)/2) ∧ Exactly (count r (depth S k)) J.Root ∧
      (∀ x, J.point x → x ≤ N) ∧ (∀ f, J.label f → f ≤ N) := by
  obtain ⟨q, eq, ch⟩ := extract V surv
  obtain ⟨w, _, exactCount⟩ := ch.prune V
  rw [eq] at exactCount
  have sub : ∀ x, Marks S r q x → (jumps S N).point x := by
    rintro _ ⟨i, hi, _, rfl⟩
    exact (ch.bounds i hi).2
  exact ⟨_, w, exactCount, fun _ hx => System.Keep.original V.laws sub hx,
    fun _ hf => hf.1.1⟩

end Family

theorem weakChain_to_UNF (h : WeakChain) : UNF := by
  intro n hn
  obtain ⟨N, S, q, V, ch⟩ := h (2*n-1)
  obtain ⟨w, _, _⟩ := ch.prune V
  rw [show (2*n-1+1)/2 = n by omega] at w
  exact ⟨_, w.1⟩

theorem D_to_strong (h : D) (n : Nat) (hn : 0 < n) :
    ∃ J : System, J.Strong n ∧ Exactly n J.Root := by
  obtain ⟨N, S, k, V, surv⟩ := h (2*n-1)
  obtain ⟨J, w, e, _⟩ := Family.finiteReduction V surv
  have eq : count (2*n-1) (S.depth k) = n := by unfold count; omega
  rw [eq] at e
  rw [show (2*n-1+1)/2 = n by omega] at w
  exact ⟨J, w, e⟩

theorem D_to_UNF (h : D) : UNF := by
  intro n hn
  obtain ⟨J, w, _⟩ := D_to_strong h n hn
  exact ⟨J, w.1⟩

theorem infinite_to_UNF (h : InfiniteFamily) : UNF := D_to_UNF (infinite_to_D h)

end Cardinals.Deletion
