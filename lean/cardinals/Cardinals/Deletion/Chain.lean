module

public import Cardinals.Deletion.Even

/-! From simultaneous survival to the weaker chain of the last paragraph
of "How deletion produces unique normal forms". -/

@[expose] public section

namespace Cardinals.Deletion

theorem existsMax {P : Nat → Prop} {N : Nat} (h : ∃ i, i ≤ N ∧ P i) :
    ∃ u, u ≤ N ∧ P u ∧ ∀ i, i ≤ N → P i → i ≤ u := by
  induction N with
  | zero =>
    obtain ⟨i, hi, p⟩ := h
    exact ⟨i, hi, p, fun _ _ _ => by omega⟩
  | succ N ih =>
    by_cases top : P (N+1)
    · exact ⟨_, Nat.le_refl _, top, fun _ h _ => h⟩
    have lower : ∀ i, i ≤ N+1 → P i → i ≤ N := by
      intro i hi p
      have : i ≠ N+1 := fun e => top (e ▸ p)
      omega
    obtain ⟨i, hi, p⟩ := h
    obtain ⟨u, hu, pu, maxu⟩ := ih ⟨i, lower i hi p, p⟩
    exact ⟨u, by omega, pu, fun j hj pj => maxu j (lower j hj pj) pj⟩

namespace Family

/-- No survival requirement on the witnesses. No request at a = k. -/
structure Step (S : Family) (k u : Nat) : Prop where
  lt : k < u
  dom : d S u = k
  supply : ∀ a < k, ∃ y, y ≤ u ∧ Trace S y k a

structure Chain (S : Family) (N r : Nat) (q : Nat → Nat) : Prop where
  bounds : ∀ i ≤ r, 0 < q i ∧ q i ≤ N
  step : ∀ i < r, Step S (q i) (q (i+1))

variable {S : Family} {N r k : Nat} {q : Nat → Nat}

theorem next (V : Valid S N) (h : Survives S N (r+1) k) :
    ∃ u, Survives S N r u ∧ Step S k u := by
  have pos := (bounds S h).1
  obtain ⟨z, sz, tz⟩ := h.2 0 (by omega)
  have zn := (bounds S sz).2
  have kz := (tz.good (V z zn).1 pos).2.2
  obtain ⟨u, _, ⟨su, du⟩, upper⟩ := existsMax
    (P := fun i => Survives S N r i ∧ d S i = k) ⟨z, zn, sz, tz.1⟩
  refine ⟨u, su, Nat.lt_of_lt_of_le kz (upper z zn ⟨sz, tz.1⟩), du, ?_⟩
  intro a ha
  obtain ⟨y, sy, ty⟩ := h.2 a (Nat.le_of_lt ha)
  exact ⟨y, upper y (bounds S sy).2 ⟨sy, ty.1⟩, ty⟩

theorem extract (V : Valid S N) (h : Survives S N r k) :
    ∃ q, q 0 = k ∧ Chain S N r q := by
  induction r generalizing k with
  | zero => exact ⟨fun _ => k, rfl, fun _ _ => bounds S h, fun _ lt => by omega⟩
  | succ r ih =>
    obtain ⟨u, su, step⟩ := next V h
    obtain ⟨q, eq, ch⟩ := ih su
    let q' : Nat → Nat := fun i => match i with
      | 0 => k
      | j+1 => q j
    refine ⟨q', rfl, ?_, ?_⟩
    · rintro (_ | j) hi
      · exact bounds S h
      exact ch.bounds j (by omega)
    · rintro (_ | j) hi
      · change Step S k (q 0)
        rw [eq]; exact step
      exact ch.step j (by omega)

namespace Chain

theorem strict (ch : Chain S N r q) {i j : Nat} (lt : i < j) (hj : j ≤ r) :
    q i < q j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have t := (ch.step j (by omega)).lt
    by_cases e : i = j
    · subst i; exact t
    exact Nat.lt_trans (ih (by omega) (by omega)) t

theorem heights (ch : Chain S N r q) (i : Nat) (hi : i ≤ r) :
    depth S (q i) = depth S (q 0) + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have s := ch.step i (by omega)
    have h : d S (q (i+1)) < q (i+1) := s.dom.symm ▸ s.lt
    rw [depth_step h, s.dom, ih (by omega), Nat.add_assoc]

end Chain

end Family

def WeakChain : Prop := ∀ r : Nat, ∃ (N : Nat) (S : Family) (q : Nat → Nat),
  S.Valid N ∧ S.Chain N r q

theorem D_to_weakChain (h : D) : WeakChain := by
  intro r
  obtain ⟨N, S, k, V, surv⟩ := h r
  obtain ⟨q, _, ch⟩ := Family.extract V surv
  exact ⟨N, S, q, V, ch⟩

end Cardinals.Deletion
