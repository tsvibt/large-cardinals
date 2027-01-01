module
public import Replay.InternalWords

@[expose] public section

/-! Tabulate a prefix-dependent first-order predicate by a single number.
Time, horizon and words belong to the arithmetic host. The number of tracks
is standard, so the tuple of prefix keys is encoded by a fixed term. -/
set_option autoImplicit false
namespace Replay.Host
variable {X : Type} [LinearOrder X]

namespace Probe
variable (R : Probe X)

def pair (x y : X) : X :=
  let s := R.ops.plus x y
  R.ops.plus (R.ops.times s s) x

structure Pairing : Prop where
  inj : ∀ {x y u v}, R.pair x y = R.pair u v → x = u ∧ y = v
  mono : ∀ {x y u v}, x ≤ u → y ≤ v → R.pair x y ≤ R.pair u v

def pack (xs : List X) : X := xs.foldr R.pair R.ops.base

end Probe

namespace Binary
variable {R : Probe X} (B : Binary R) {V : Type} [Frame X V]

def index (t : X) (xs : List X) : X :=
  R.pack (t :: xs.map (fun w => B.key w (R.ops.next t)))

theorem getD_term (xs : List (V → X)) (hxs : ∀ g ∈ xs, B.Term g) (i : ℕ) :
    B.Term (fun z => (xs.map (fun g => g z)).getD i R.ops.base) := by
  by_cases hi : i < xs.length
  · simpa only [List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some] using
      hxs xs[i] (List.getElem_mem hi)
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_none (le_of_not_gt hi),Option.map_none,Option.getD_none]
    exact .const _

theorem index_term (t : V → X) (xs : List (V → X)) (ht : B.Term t)
    (hxs : ∀ g ∈ xs, B.Term g) :
    B.Term (fun z => B.index (t z) (xs.map (fun g => g z))) := by
  have pair {x y : V → X} (hx : B.Term x) (hy : B.Term y) :
      B.Term (fun z => R.pair (x z) (y z)) :=
    .add (.mul (.add hx hy) (.add hx hy)) hx
  unfold index
  apply pair ht
  induction xs with
  | nil => exact .const _
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.forall_mem_cons.mp hxs
    exact pair (.key hx (.next ht)) (ih hxs)

theorem index_const (xs : List X) (t : V → X) (ht : B.Term t) :
    B.Term (fun z => B.index (t z) xs) := by
  have hh : ∀ g ∈ xs.map (fun w => fun _ : V => w), B.Term g := by
    intro g hg
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hg
    exact .const _
  simpa [Function.comp_def] using B.index_term t _ ht hh

/-- Quantify a fixed number of numerical variables by a block of
individual first-order quantifiers. The substitution premise handles
the already-bound variables when extending the block. -/
theorem exists_list_form (n : ℕ) (p : V → List X → Prop)
    (hp : ∀ {W : Type} [Frame X W] (f : W → V), (∀ g, B.Term g → B.Term (g ∘ f)) →
      ∀ xs : List (W → X), (∀ g ∈ xs, B.Term g) →
      B.Form (fun w => p (f w) (xs.map (fun g => g w)))) :
    B.Form (fun v => ∃ xs, xs.length = n ∧ p v xs) := by
  induction n generalizing V with
  | zero =>
    simp only [List.length_eq_zero_iff,exists_eq_left]
    exact hp id (fun _ hg => hg) [] (by simp)
  | succ n ih =>
    have e : (fun v => ∃ xs, xs.length = n+1 ∧ p v xs) =
        (fun v => ∃ x, ∃ ys, ys.length = n ∧ p v (x :: ys)) := by
      funext v
      apply propext
      constructor
      · rintro ⟨_ | ⟨x,ys⟩,hlen,hp⟩
        · simp at hlen
        · exact ⟨x,ys,Nat.succ.inj hlen,hp⟩
      · rintro ⟨x,ys,hlen,hp⟩
        exact ⟨x :: ys,congrArg Nat.succ hlen,hp⟩
    rw [e]
    apply Form.ex
    refine ih (fun z : X × V => fun ys => p z.2 (z.1 :: ys)) ?_
    intro W _ f hf xs hxs
    exact hp (fun w => (f w).2) (fun _ hg => hf _ (.lift hg))
      ((fun w => (f w).1) :: xs) (List.forall_mem_cons.mpr ⟨hf _ .top,hxs⟩)

def cell (N : X) (l : ℕ) (D : X → List X → Prop) (i : X) : Prop :=
  ∃ t, t < N ∧ ∃ xs, xs.length = l ∧ B.index t xs = i ∧ D t xs

theorem cell_form (N : X) (l : ℕ) (D : X → List X → Prop)
    (hd : ∀ {W : Type} [Frame X W] (t : W → X) (xs : List (W → X)), B.Term t →
      (∀ g ∈ xs, B.Term g) → B.Form (fun z => D (t z) (xs.map (fun g => g z))))
    {i : V → X} (hi : B.Term i) :
    B.Form (fun z => B.cell N l D (i z)) := by
  unfold cell
  apply Form.ex
  apply Form.conj (.lt .top (.const N))
  apply B.exists_list_form l (fun z : X × V => fun xs => B.index z.1 xs = i z.2 ∧ D z.1 xs)
  intro W _ f hf xs hxs
  have ht : B.Term (fun z => (f z).1) := hf _ .top
  exact .conj (.eq (B.index_term _ xs ht hxs) (hf _ (.lift hi))) (hd _ xs ht hxs)

/-- Comprehension below a numerical horizon for any first-order
predicate stable under substitution of the free index. -/
theorem word_of_form (ind : B.Induction) (h : R.Laws) (P : X → Prop)
    (hf : ∀ {W : Type} [Frame X W] {i : W → X}, B.Term i → B.Form (fun z => P (i z)))
    (N : X) : ∃ w, ∀ j, j < N → (R.digit w j = true ↔ P j) := by
  classical
  let bit := fun j => decide (P j)
  have he (w j : X) : R.digit w j = bit j ↔
      ((R.digit w j = true → P j) ∧ (P j → R.digit w j = true)) := by
    rw [Bool.eq_iff_iff,iff_iff_implies_and_implies (a := R.digit w j = true)]
    simp [bit]
  have hw : B.Form (fun k => ∃ w, ∀ j, j < k → R.digit w j = bit j) := by
    simp only [he]
    apply Form.ex
    apply Form.all
    apply Form.imp (.lt .top (.lift (.lift .input)))
    exact .conj (.imp (.bit true (.lift .top) .top) (hf .top))
      (.imp (hf .top) (.bit true (.lift .top) .top))
  obtain ⟨w,hw'⟩ := written ind h bit hw N
  exact ⟨w,fun j hj => by rw [hw' j hj]; simp [bit]⟩

theorem pack_inj (pair : R.Pairing) {xs ys : List X}
    (hl : xs.length = ys.length) (he : R.pack xs = R.pack ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨hxy,h⟩ := pair.inj he
      exact congrArg₂ List.cons hxy (ih (Nat.succ.inj hl) h)

theorem pack_le (pair : R.Pairing) (k : X) (xs : List X) (hx : ∀ x ∈ xs, x ≤ k) :
    R.pack xs ≤ R.pack (List.replicate xs.length k) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨hl,hr⟩ := List.forall_mem_cons.mp hx
    rw [List.length_cons,List.replicate_succ]
    exact pair.mono hl (ih hr)

def ceiling (R : Probe X) (N : X) (l : ℕ) : X :=
  R.ops.next (R.pair N (R.pack (List.replicate l (R.exp (R.ops.next N)))))

theorem index_lt (h : R.Laws) (pair : R.Pairing) {N t : X} (ht : t < N) (xs : List X) :
    B.index t xs < ceiling R N xs.length := by
  apply (below_next h).mpr
  apply pair.mono ht.le
  have hu (w : X) : B.key w (R.ops.next t) ≤ R.exp (R.ops.next N) := by
    have h1 : R.ops.next t ≤ N := (h.basic.next_le _ _).mpr ht
    have h2 : R.ops.next (R.ops.next t) ≤ R.ops.next N :=
      (h.basic.next_le _ _).mpr (lt_of_le_of_lt h1 (current h _))
    exact le_trans (B.range _ _).2.le (h.mono h2)
  have hb := pack_le pair (R.exp (R.ops.next N)) (xs.map (fun w => B.key w (R.ops.next t)))
    (by simp only [List.forall_mem_map]; exact fun w _ => hu w)
  rwa [List.length_map] at hb

theorem cell_iff (h : R.Laws) (pair : R.Pairing) (N : X) (l : ℕ) (D : X → List X → Prop)
    (hc : ∀ t (xs ys : List X), xs.length = l → ys.length = l →
      (∀ i j, j ≤ t → R.digit (xs.getD i R.ops.base) j = R.digit (ys.getD i R.ops.base) j) →
      (D t xs ↔ D t ys))
    {t : X} (ht : t < N) {xs : List X} (hl : xs.length = l) :
    B.cell N l D (B.index t xs) ↔ D t xs := by
  refine ⟨?_,fun hd => ⟨t,ht,xs,hl,rfl,hd⟩⟩
  rintro ⟨u,_,ys,hy,he,hd⟩
  unfold index at he
  have e := pack_inj pair (by simp [hl,hy]) he
  obtain ⟨rfl,he'⟩ := List.cons.inj e
  apply (hc _ _ _ hy hl ?_).mp hd
  intro i j hj
  have hk := congrArg (fun zs : List X => zs.getD i (B.key R.ops.base (R.ops.next u))) he'
  simp only [getD_map] at hk
  have hj' := (below_next h).mpr hj
  exact (B.low _ _ _ hj').symm.trans ((congrArg (fun z => R.digit z j) hk).trans
    (B.low _ _ _ hj'))

/-- A single bounded word tabulates all entries. Equal addresses imply
equal times and equal prefixes, and the hypothesis on D makes duplicate
presentations agree. Unused addresses are set to false. -/
theorem tabulate (ind : B.Induction) (h : R.Laws) (pair : R.Pairing) (N : X) (l : ℕ)
    (D : X → List X → Prop)
    (hc : ∀ t (xs ys : List X), xs.length = l → ys.length = l →
      (∀ i j, j ≤ t → R.digit (xs.getD i R.ops.base) j = R.digit (ys.getD i R.ops.base) j) →
      (D t xs ↔ D t ys))
    (hd : ∀ {W : Type} [Frame X W] (t : W → X) (xs : List (W → X)), B.Term t →
      (∀ g ∈ xs, B.Term g) → B.Form (fun z => D (t z) (xs.map (fun g => g z)))) :
    ∃ p : X, ∀ t < N, ∀ xs : List X, xs.length = l →
      (R.digit p (B.index t xs) = true ↔ D t xs) := by
  obtain ⟨p,hp⟩ := B.word_of_form ind h (B.cell N l D)
    (fun hi => B.cell_form N l D hd hi) (ceiling R N l)
  refine ⟨p,fun t ht xs hl => ?_⟩
  have hj := B.index_lt h pair ht xs
  rw [hl] at hj
  exact (hp _ hj).trans (B.cell_iff h pair N l D hc ht hl)

/-! Derive the elementary pairing laws by first-order induction.
For s = x + y < t, the address s² + x is below t × (s+1) ≤ t².
The equal-sum case reduces to cancellation for addition. -/

theorem pairing (ind : B.Induction) (h : R.Laws) : R.Pairing := by
  let add := R.ops.plus
  let mul := R.ops.times
  let S := R.ops.next
  let z := R.ops.base
  have hz : ∀ x, add x z = x := h.basic.add_zero
  have hs : ∀ x y, add x (S y) = S (add x y) := h.basic.add_next
  have hm : ∀ x y, mul x (S y) = add (mul x y) x := h.basic.mul_next
  have az : ∀ x, mul x z = z := h.basic.mul_zero
  have ar (a : X) : StrictMono (add a) := by
    let p := fun y => ∀ x, x < y → add a x < add a y
    have hp : B.Form p := .all (p := fun x y => x < y → add a x < add a y)
      (.imp (.lt .top (.lift .input))
        (.lt (.add (.const a) .top) (.add (.const a) (.lift .input))))
    intro x y hxy
    refine ind p hp (fun _ he => (not_lt_of_ge (h.basic.least _) he).elim) ?_ y x hxy
    intro k hk j hj
    change add a j < add a (S k)
    rw [hs]
    apply (below_next h).mpr
    rcases ((below_next h).mp hj).eq_or_lt with rfl | hl
    · exact le_rfl
    · exact (hk j hl).le
  have al (x y : X) (hxy : x ≤ y) (t : X) : add x t ≤ add y t := by
    have hp : B.Form (fun t => add x t ≤ add y t) := by
      simp only [← not_lt]
      exact .neg (.lt (.add (.const y) .input) (.add (.const x) .input))
    refine ind _ hp (by change add x z ≤ add y z; rwa [hz,hz]) ?_ t
    intro k hk
    change add x (S k) ≤ add y (S k)
    rw [hs,hs]
    exact (h.basic.next_le _ _).mpr (lt_of_le_of_lt hk (current h _))
  have am {x y u v : X} (hx : x ≤ u) (hy : y ≤ v) : add x y ≤ add u v :=
    le_trans (al _ _ hx _) ((ar u).monotone hy)
  have ml (x y : X) (hxy : x ≤ y) (t : X) : mul x t ≤ mul y t := by
    have hp : B.Form (fun t => mul x t ≤ mul y t) := by
      simp only [← not_lt]
      exact .neg (.lt (.mul (.const y) .input) (.mul (.const x) .input))
    refine ind _ hp (by change mul x z ≤ mul y z; rw [az,az]) ?_ t
    intro k hk
    change mul x (S k) ≤ mul y (S k)
    rw [hm,hm]
    exact am hk hxy
  have mr (a : X) : Monotone (mul a) := by
    let p := fun y => ∀ x, x < y → mul a x ≤ mul a y
    have hp : B.Form p := by
      unfold p
      simp only [← not_lt]
      apply Form.all
      exact .imp (.lt .top (.lift .input))
        (.neg (.lt (.mul (.const a) (.lift .input)) (.mul (.const a) .top)))
    intro x y hxy
    rcases hxy.eq_or_lt with rfl | lt
    · exact le_rfl
    refine ind p hp (fun _ he => (not_lt_of_ge (h.basic.least _) he).elim) ?_ y x lt
    intro k hk j hj
    have le : mul a k ≤ mul a (S k) := by
      rw [hm]
      exact (hz _).symm.le.trans ((ar _).monotone (h.basic.least _))
    exact le_trans (by
      rcases ((below_next h).mp hj).eq_or_lt with rfl | hl
      · exact le_rfl
      · exact hk _ hl) le
  have gap {x y u v : X} (e : add x y < add u v) : R.pair x y < R.pair u v := by
    let s := add x y
    let t := add u v
    have le : x ≤ s := (hz _).symm.le.trans ((ar _).monotone (h.basic.least _))
    have ls : S s ≤ t := (h.basic.next_le _ _).mpr e
    have lt₁ : add (mul s s) x < add (mul t s) t :=
      lt_of_le_of_lt (al _ _ (ml _ _ e.le _) _) (ar _ (lt_of_le_of_lt le e))
    rw [← hm] at lt₁
    have lt₂ := lt_of_lt_of_le lt₁ (mr t ls)
    exact lt_of_lt_of_le lt₂ ((hz _).symm.le.trans ((ar _).monotone (h.basic.least _)))
  constructor
  · intro x y u v eq
    rcases lt_trichotomy (add x y) (add u v) with lt|e|gt
    · exact False.elim ((ne_of_lt (gap lt)) eq)
    · change add (mul (add x y) (add x y)) x = add (mul (add u v) (add u v)) u at eq
      rw [e] at eq
      have ex := (ar _).injective eq
      subst u
      exact ⟨rfl,(ar _).injective e⟩
    · exact False.elim ((ne_of_lt (gap gt)) eq.symm)
  · intro x y u v hx hy
    have e := am hx hy
    exact am ((ml _ _ e _).trans (mr _ e)) hx

end Binary
end Replay.Host
