module
public import Replay.Tabulate

@[expose] public section

/-! A table on a fixed number of tracks can be read on longer inputs.
The address beyond the fixed prefix is a single bounded host number,
so this construction never unfolds a possibly nonstandard number of tracks. -/
set_option autoImplicit false
namespace Replay.Host.Diagonal
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}

def glue (R : Probe X) (xs : List X) (Y : X) := xs.foldr R.pair Y

private theorem glue_terms {V : Type} [Frame X V] {Y : V → X} (xs : List (V → X))
    (hx : ∀ g ∈ xs, B.Term g) (hy : B.Term Y) :
    B.Term (fun z => glue R (xs.map (fun g => g z)) (Y z)) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    obtain ⟨ht,hr⟩ := List.forall_mem_cons.mp hx
    have s := Binary.Term.add ht (ih hr)
    exact .add (.mul s s) ht

theorem glue_term {V : Type} [Frame X V] {Y : V → X} (xs : List X) (hy : B.Term Y) :
    B.Term (fun z => glue R xs (Y z)) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    have s := Binary.Term.add (.const x) ih
    exact .add (.mul s s) (.const x)

private theorem glue_inj (pair : R.Pairing) {xs ys : List X} {Y Z : X}
    (hl : xs.length = ys.length) (he : glue R xs Y = glue R ys Z) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨hxy,h⟩ := pair.inj he
      exact congrArg₂ List.cons hxy (ih (Nat.succ.inj hl) h)

theorem glue_le (pair : R.Pairing) {xs : List X} {k Y H : X}
    (hx : ∀ x ∈ xs, x ≤ k) (hy : Y ≤ H) :
    glue R xs Y ≤ glue R (List.replicate xs.length k) H := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    obtain ⟨h₁,h₂⟩ := List.forall_mem_cons.mp hx
    rw [List.length_cons,List.replicate_succ]
    exact pair.mono h₁ (ih h₂)

/-- Quantify directly over the fields of the address. Neither valid
keys nor a bound on the suffix is required for the defining formula. -/
private def readAt (R : Probe X) (p : X) (n : ℕ) (i : X) : Prop :=
  ∃ Y, ∃ xs : List X, xs.length = n ∧ glue R xs Y = i ∧ R.digit p (R.pack xs) = true

private theorem read_form (p : X) (n : ℕ) {V : Type} [Frame X V] {i : V → X} (hi : B.Term i) :
    B.Form (fun z => readAt R p n (i z)) := by
  unfold readAt
  apply Binary.Form.ex
  apply B.exists_list_form n (fun z : X × V => fun xs =>
    glue R xs z.1 = i z.2 ∧ R.digit p (R.pack xs) = true)
  intro W _ f hf xs hxs
  exact .conj (.eq (glue_terms xs hxs (hf _ .top)) (hf _ (.lift hi)))
    (.bit true (.const p) (glue_terms xs hxs (.const R.ops.base)))

private theorem read_iff (pair : R.Pairing) {p Y : X} {xs : List X} {n : ℕ}
    (hl : xs.length = n) :
    readAt R p n (glue R xs Y) ↔ R.digit p (R.pack xs) = true := by
  refine ⟨?_,fun h => ⟨Y,xs,hl,rfl,h⟩⟩
  rintro ⟨Z,ys,hlen,he,hbit⟩
  rwa [glue_inj pair (hlen.trans hl.symm) he] at hbit


/-- Pad every table uniformly for all suffix addresses at most `H`.
The time horizon and the suffix bound are arbitrary elements of the host. -/
theorem pad (h : R.Laws) (ind : B.Induction) (N H : X) (l : ℕ) :
    ∃ f : X → X, ∀ p t, t < N → ∀ xs : List X, xs.length = l → ∀ Y, Y ≤ H →
      R.digit (f p) (glue R (t :: xs.map (fun x => B.key x (R.ops.next t))) Y) =
        R.digit p (B.index t xs) := by
  have pair := B.pairing ind h
  let k := max N (R.exp (R.ops.next N))
  let bound := R.ops.next (glue R (List.replicate (l+1) k) H)
  choose f hf using fun p => B.word_of_form ind h (readAt R p (l+1))
    (fun hi => read_form p (l+1) hi) bound
  refine ⟨f,fun p t ht xs hl Y hy => ?_⟩
  let zs := t :: xs.map (fun x => B.key x (R.ops.next t))
  have hz : zs.length = l+1 := by simp [zs,hl]
  have le : ∀ z ∈ zs, z ≤ k := by
    refine List.forall_mem_cons.mpr ⟨ht.le.trans (le_max_left _ _),?_⟩
    simp only [List.forall_mem_map]
    intro x _
    have ht' : R.ops.next t ≤ N := (h.basic.next_le _ _).mpr ht
    have ht'' : R.ops.next (R.ops.next t) ≤ R.ops.next N :=
      (h.basic.next_le _ _).mpr (lt_of_le_of_lt ht' (Binary.current h _))
    exact (B.range _ _).2.le.trans ((h.mono ht'').trans (le_max_right _ _))
  have lt : glue R zs Y < bound := by
    apply (Binary.below_next h).mpr
    simpa only [hz] using glue_le pair le hy
  exact Bool.eq_iff_iff.mpr ((hf p _ lt).trans (read_iff pair hz))

end Replay.Host.Diagonal
