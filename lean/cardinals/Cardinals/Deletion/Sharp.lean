module

public import Cardinals.Deletion.Example

/-! increasing-lists/README.md, "Sharp second round and termination". -/

@[expose] public section

namespace Cardinals.Deletion.Family

variable {S : Family} {N r k y z : Nat}

theorem Trace.above (t : Trace S z k 0) {x : Nat} (hx : x ∈ S z) : k < x := by
  by_cases le : x ≤ k
  · have := (t.2 x le).mp hx
    omega
  omega

theorem interval_bound {l : List Nat} (nd : l.Nodup)
    (h : ∀ x ∈ l, k < x ∧ x ≤ N) : l.length ≤ N - k := by
  have sub : l ⊆ List.range' (k+1) (N-k) := by
    intro x hx
    obtain ⟨lo, hi⟩ := h x hx
    exact List.mem_range'.mpr ⟨x-(k+1), by omega, by simp; omega⟩
  simpa using nd.length_le_of_subset sub

theorem Trace.doubles (t : Trace S y k 0) (o : Ordered S y) (pos : 0 < k) :
    2*k+1 ≤ y := by
  have b := interval_bound (N := y-1) (k := k) (l := S y)
    (o.2.imp fun lt => Nat.ne_of_lt lt)
    (fun x hx => ⟨t.above hx, by have := o.1 x hx; omega⟩)
  change d S y ≤ _ at b
  rw [t.1] at b
  omega

theorem growth (V : Valid S N) (h : Survives S N r k) :
    2^r * (k+1) ≤ N+1 := by
  induction r generalizing k with
  | zero => simpa using Nat.add_le_add_right (bounds S h).2 1
  | succ r ih =>
    obtain ⟨y, sy, ty⟩ := h.2 0 (by omega)
    have a := ty.doubles (V y (bounds S sy).2).1 (bounds S h).1
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : 2*(k+1) ≤ y+1)) (ih sy)

/-- Count the whole range of trace requests, including the last one. -/
theorem pack (h : Survives S N 1 y) (m : Nat) (hm : m ≤ y) :
    ∃ l : List Nat, l.length = m+1 ∧ l.Nodup ∧
      ∀ x ∈ l, x ≤ N ∧ ∃ a ≤ m, Trace S x y a := by
  induction m with
  | zero =>
    obtain ⟨u, su, tu⟩ := h.2 0 hm
    have un := (bounds S su).2
    refine ⟨[u], rfl, by simp, ?_⟩
    intro x hx
    have e := List.mem_singleton.mp hx
    subst x
    exact ⟨un, 0, Nat.le_refl _, tu⟩
  | succ m ih =>
    obtain ⟨l, len, nd, mem⟩ := ih (by omega)
    obtain ⟨u, su, tu⟩ := h.2 (m+1) hm
    have un := (bounds S su).2
    have fresh : u ∉ l := by
      intro hu
      obtain ⟨_, a, ha, t⟩ := mem u hu
      have v := (tu.2 a (by omega)).mpr (by omega)
      have := (t.2 a (by omega)).mp v
      omega
    refine ⟨u :: l, by simp [len], List.nodup_cons.mpr ⟨fresh, nd⟩, ?_⟩
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst x; exact ⟨un, _, Nat.le_refl _, tu⟩
    | inr hl =>
      obtain ⟨xn, a, ha, ta⟩ := mem x hl
      exact ⟨xn, a, by omega, ta⟩

theorem active_round (V : Valid S N) (h : Survives S N 1 y) (a : d S y < y) :
    3*y+1 ≤ N := by
  obtain ⟨l, len, nd, mem⟩ := pack h y (Nat.le_refl _)
  obtain ⟨z, sz, tz⟩ := h.2 0 (by omega)
  have zn := (bounds S sz).2
  have O := (V z zn).1
  have dom : ∀ x ∈ l, d S x = y := by
    intro x hx
    obtain ⟨_, _, _, t⟩ := mem x hx
    exact t.1
  have high : ∀ x ∈ S z, y < d S x := by
    intro x hx
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hx
    change i < d S z at hi
    rw [← (proper hi).trans eq, V.transport_d zn hi]
    have := (V _ (V.inner zn hi)).1.size
    exact tz.above (member (by omega : d S i < d S z))
  have both : (l ++ S z).Nodup := by
    refine List.nodup_append.mpr ⟨nd, O.2.imp (fun b => Nat.ne_of_lt b), ?_⟩
    intro x hx w hw eq
    subst w
    have := dom x hx
    have := high x hw
    omega
  have b := interval_bound (N := N) (k := y) both (by
    intro x hx
    cases List.mem_append.mp hx with
    | inl hl =>
      have xn := (mem x hl).1
      have := (V x xn).1.size
      have := dom x hl
      have ne : x ≠ y := by intro e; subst x; omega
      exact ⟨by omega, xn⟩
    | inr hs =>
      exact ⟨tz.above hs, Nat.le_trans (Nat.le_of_lt (O.1 _ hs)) zn⟩)
  rw [List.length_append, len, show (S z).length = y from tz.1] at b
  omega

theorem second (V : Valid S N) (h : Survives S N 2 k) : 10 ≤ N := by
  obtain ⟨y, sy, ty⟩ := h.2 0 (by omega)
  have p := (bounds S h).1
  have b := ty.doubles (V y (bounds S sy).2).1 p
  have := active_round V sy (by rw [ty.1]; omega)
  omega

theorem twoRounds_iff (N : Nat) :
    (∃ (S : Family) (k : Nat), Valid S N ∧ Survives S N 2 k) ↔ 10 ≤ N := by
  constructor
  · rintro ⟨_, _, V, h⟩
    exact second V h
  intro le
  refine ⟨Example.ten, 1, ?_, enlarge _ le ((Example.rounds 1).2.1.mpr rfl)⟩
  have full : ∀ i, ¬ i ≤ 10 → Example.ten i = List.range i := by
    intro i hi
    unfold Example.ten
    split <;> first | rfl | omega
  have ord : ∀ i, Ordered Example.ten i := by
    intro i
    by_cases small : i ≤ 10
    · exact (Example.valid i small).1
    unfold Ordered
    rw [full i small]
    refine ⟨fun _ h => List.mem_range.mp h, List.pairwise_iff_getElem.mpr ?_⟩
    intro x z hx hz lt
    simpa using lt
  intro i _
  by_cases small : i ≤ 10
  · exact Example.valid i small
  have size : d Example.ten i = i := by simp [d, full i small]
  have fix : ∀ x < i, row Example.ten i x = x := by
    intro x hx
    exact (ord i).fix (by rw [(ord i).inactive size]; exact hx)
  refine ⟨ord i, ?_⟩
  intro x z hx hz
  rw [size] at hx hz
  rw [fix _ hx, fix _ hz]
  exact fix _ (Nat.lt_of_le_of_lt ((ord x).bound z) hx)

end Cardinals.Deletion.Family
