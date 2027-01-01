module

public import Cardinals.Triples.Windows
public import Cardinals.Triples.Generation
public import Mathlib.Data.Fintype.EquivFin

/-! U3 of the upper audit, from windows to finite quadruple tables.
Use the ordinary order on the ambient positions, including their marker.
The ambient labels need not satisfy *any* fixed bound on orbit length. -/
@[expose] public section

namespace Cardinals.Triples

universe u v w

variable {α : Type u} {β : Type v} [LinearOrder β]

/-- The properties needed of one width of the filter hierarchy. -/
structure FilterAction (e : α) (op : α → α → α) (β : Type v) [LinearOrder β] where
  d : α → β
  act : α → β → β
  marker : β
  bound : ∀ i, i ≤ marker
  first_iff : ∀ x, d x = marker ↔ x = e
  mono : ∀ x, Monotone (act x)
  fix : ∀ x i, i < d x → act x i = i
  crossing : ∀ x, ∃ n : ℕ, (act x)^[n] (d x) = marker
  first_mul : ∀ x y, d (op x y) = act x (d y)
  transport : ∀ x y i, act (op x y) (act x i) = act x (act y i)
  zero_right : ∀ x, op x e = e
  ld : ∀ x y z, op x (op y z) = op (op x y) (op x z)

namespace FilterAction
variable {e : α} {op : α → α → α} (A : FilterAction e op β)

theorem saturated (x : α) : A.act x A.marker = A.marker := by
  have h := A.first_mul x e
  rw [A.zero_right, (A.first_iff e).mpr rfl] at h
  exact h.symm

/-- Any failure to rise before the marker would bound the orbit. -/
theorem raise (x : α) (i : β) (hx : A.d x ≤ i) (hi : i < A.marker) :
    i < A.act x i := by
  by_contra! h
  have bound (n : ℕ) : (A.act x)^[n] (A.d x) ≤ i := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (A.mono x ih).trans h
  obtain ⟨n, hn⟩ := A.crossing x
  exact hi.not_ge (hn ▸ bound n)

/-- Restrict to the width *just above* t, then pad back. -/
def HasClip : Prop :=
  ∀ x t, A.d x ≤ t → t < A.marker →
    ∃ y, A.d y = A.d x ∧ ∀ i, A.act y i = if A.act x i ≤ t then A.act x i else A.marker

/-- The canonical row P at the next width fixes all inputs through t.
This is a property of the ordinal action alone. -/
def HasCuts : Prop :=
  ∀ t, t < A.marker → ∃ p, ∀ i, A.act p i = if i ≤ t then i else A.marker

/-- The row P * x implements clipping. For inputs beyond t use the fact
that x moves t and hence P * x has already saturated there. This avoids
any requirement that P preserve individual labels below its cut. -/
theorem clip_of_cuts (cuts : A.HasCuts) : A.HasClip := by
  intro x t hx ht
  obtain ⟨p, hp⟩ := cuts t ht
  have low (i : β) (hi : i ≤ t) :
      A.act (op p x) i = if A.act x i ≤ t then A.act x i else A.marker := by
    have h := A.transport p x i
    rwa [hp i, ite_eq_left hi, hp (A.act x i)] at h
  refine ⟨op p x, by rw [A.first_mul, hp, ite_eq_left hx], ?_⟩
  intro i
  rcases le_total i t with h | h
  · exact low i h
  have rise := A.raise x t hx ht
  rw [ite_eq_right (rise.trans_le (A.mono x h)).not_ge]
  have sat := low t le_rfl
  rw [ite_eq_right rise.not_ge] at sat
  exact le_antisymm (A.bound _) (sat ▸ A.mono (op p x) h)

def Window (x : α) (a b c d : β) : Prop :=
  A.d x = a ∧ A.act x a = b ∧ A.act x b = c ∧ A.act x c = d

def Short (x : α) : Prop := (A.act x)^[4] (A.d x) = A.marker

variable {A} {x y : α} {a b c d : β}

theorem Window.clip (win : A.Window x a b c d) (cut : A.HasClip)
    (ab : a < b) (bc : b < c) (cd : c < d) (dt : d < A.marker) :
    ∃ y, A.Window y a b c d ∧ A.Short y := by
  obtain ⟨h, ha, hb, hc⟩ := win
  have hxd : A.d x ≤ d := h ▸ (ab.trans (bc.trans cd)).le
  obtain ⟨y, hy, clip⟩ := cut x d hxd dt
  have a' : A.act y a = b := by rw [clip, ha, ite_eq_left (bc.trans cd).le]
  have b' : A.act y b = c := by rw [clip, hb, ite_eq_left cd.le]
  have c' : A.act y c = d := by rw [clip, hc, ite_eq_left le_rfl]
  have d' : A.act y d = A.marker := by rw [clip, ite_eq_right (A.raise x d hxd dt).not_ge]
  refine ⟨y, ⟨hy.trans h, a', b', c'⟩, ?_⟩
  change A.act y (A.act y (A.act y (A.act y (A.d y)))) = _
  rw [hy, h, a', b', c', d']

theorem orbit_mul (A : FilterAction e op β) (x y : α) (n : ℕ) :
    (A.act (op x y))^[n] (A.d (op x y)) = A.act x ((A.act y)^[n] (A.d y)) := by
  induction n with
  | zero => exact A.first_mul x y
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, A.transport]

theorem Short.mul (h : A.Short y) (x : α) : A.Short (op x y) := by
  rw [Short, A.orbit_mul, show (A.act y)^[4] (A.d y) = _ from h, A.saturated]

theorem short_generated {S : Set α} (hs : ∀ t ∈ S, A.Short t) (h : Generated e op S x) :
    A.Short x := by
  induction h with
  | unit =>
    rw [Short, (A.first_iff e).mpr rfl]
    exact Function.iterate_fixed (A.saturated e) 4
  | gen h => exact hs _ h
  | mul _ _ _ ih => exact ih.mul _

theorem Short.compare (h : A.Short x) (y : α) :
    (op x)^[4] y = e ↔ A.d x ≤ A.d y := by
  have eqn : A.d ((op x)^[4] y) = (A.act x)^[4] (A.d y) := by
    change A.d (op x (op x (op x (op x y)))) = _
    simp only [A.first_mul]
    rfl
  rw [← A.first_iff, eqn]
  constructor
  · intro eq
    by_contra! hy
    rw [Function.iterate_fixed (A.fix x _ hy) 4] at eq
    exact hy.not_ge (eq.symm ▸ A.bound _)
  · intro le
    exact le_antisymm (A.bound _) ((show (A.act x)^[4] (A.d x) = _ from h) ▸
      (A.mono x).iterate 4 le)

variable {S : Set α}

abbrev Rows (e : α) (op : α → α → α) (S : Set α) :=
  {x : α // Generated e op S x}

def mul (x y : Rows e op S) : Rows e op S := ⟨op x.val y.val, .mul x.property y.property⟩

def one (e : α) (op : α → α → α) (S : Set α) : Rows e op S := ⟨e, .unit⟩

theorem compare (hs : ∀ t ∈ S, A.Short t) (x y : Rows e op S) :
    (mul x)^[4] y = one e op S ↔ A.d x.val ≤ A.d y.val := by
  rw [Subtype.ext_iff]
  exact (short_generated hs x.property).compare y.val

/-- The order-four comparison on the generated algebra is the first-move order. -/
def table (A : FilterAction e op β) (unit_left : ∀ y, op e y = y)
    (hs : ∀ t ∈ S, A.Short t) : Table (Rows e op S) 4 where
  e := one e op S
  op := mul
  unit_left x := Subtype.ext (unit_left x.val)
  zero_right x := Subtype.ext (A.zero_right x.val)
  ld x y z := Subtype.ext (A.ld x.val y.val z.val)
  refl x := (compare hs x x).mpr le_rfl
  trans p q := (compare hs _ _).mpr (((compare hs _ _).mp p).trans ((compare hs _ _).mp q))
  total x y := by rw [compare hs, compare hs]; exact le_total _ _

theorem tie_iff (unit_left : ∀ y, op e y = y) (hs : ∀ t ∈ S, A.Short t)
    (x y : Rows e op S) : (A.table unit_left hs).tie x y ↔ A.d x.val = A.d y.val := by
  change ((mul x)^[4] y = one e op S ∧ (mul y)^[4] x = one e op S) ↔ _
  rw [compare hs, compare hs, le_antisymm_iff]

theorem lt_iff (unit_left : ∀ y, op e y = y) (hs : ∀ t ∈ S, A.Short t)
    (x y : Rows e op S) : (A.table unit_left hs).lt x y ↔ A.d x.val < A.d y.val := by
  change (¬ (mul y)^[4] x = one e op S) ↔ _
  rw [compare hs, not_le]

theorem orbit_window (x : Rows e op S) (w : A.Window x.val a b c d) :
    A.d x.val = a ∧ A.d (mul x x).val = b ∧ A.d (mul x (mul x x)).val = c ∧
      A.d (mul x (mul x (mul x x))).val = d := by
  obtain ⟨h, ha, hb, hc⟩ := w
  simp only [mul, A.first_mul, h, ha, hb, hc, and_self]

end FilterAction

namespace Table
variable {γ : Type w} {r : ℕ} (T : Table α r) (f : α ≃ γ)

def relabelOp (a b : γ) : γ := f (T.op (f.symm a) (f.symm b))

theorem relabel_compare (a b : γ) :
    (T.relabelOp f a)^[r] b = f T.e ↔ T.le (f.symm a) (f.symm b) := by
  have h : Function.Semiconj f.symm (T.relabelOp f a) (T.op (f.symm a)) :=
    fun _ => f.symm_apply_apply _
  rw [← f.symm.injective.eq_iff, h.iterate_right r b, f.symm_apply_apply]
  rfl

/-- Carry all labels through an equivalence, preserving the comparison on the nose. -/
def relabel : Table γ r where
  e := f T.e
  op := T.relabelOp f
  unit_left x := by simp [relabelOp, T.unit_left]
  zero_right x := by simp [relabelOp, T.zero_right]
  ld x y z := by simp only [relabelOp, Equiv.symm_apply_apply]; rw [T.ld]
  refl x := (T.relabel_compare f _ _).mpr (T.refl _)
  trans p q := (T.relabel_compare f _ _).mpr
    (T.trans ((T.relabel_compare f _ _).mp p) ((T.relabel_compare f _ _).mp q))
  total x y := by rw [relabel_compare, relabel_compare]; exact T.total _ _

theorem relabel_op (x y : α) : (T.relabel f).op (f x) (f y) = f (T.op x y) := by
  simp [relabel, relabelOp]

theorem relabel_le (x y : α) : (T.relabel f).le (f x) (f y) ↔ T.le x y := by
  simpa [le, relabel] using T.relabel_compare f (f x) (f y)

theorem relabel_marked {ι : Type*} [LT ι] {m : ι → α} (h : T.Marked m) :
    (T.relabel f).Marked (f ∘ m) := by
  change (∀ i, ¬ (T.relabel f).le (f T.e) (f (m i))) ∧
    ∀ i j, i < j → ¬ (T.relabel f).le (f (m j)) (f (m i))
  simp only [T.relabel_le]
  exact h

theorem relabel_isQ {ι : Type*} [LT ι] {m : ι → α} (h : T.IsQ m) :
    (T.relabel f).IsQ (f ∘ m) := by
  refine ⟨T.relabel_marked f h.1, ?_⟩
  intro i j k l ij jk kl
  obtain ⟨x, hx⟩ := h.2 i j k l ij jk kl
  exact ⟨f x, by
    simp only [Function.comp_apply, four, three, tie, T.relabel_op, T.relabel_le]
    exact hx⟩

theorem relabel_isF {ι : Type*} [LT ι] {m : ι → α} (h : T.IsF m) :
    (T.relabel f).IsF (f ∘ m) := by
  refine ⟨T.relabel_marked f h.1, ?_, ?_⟩
  · intro i j k ij jk
    obtain ⟨x, hx⟩ := h.2.1 i j k ij jk
    exact ⟨f x, by simp only [Function.comp_apply, three, tie, T.relabel_op, T.relabel_le]; exact hx⟩
  · intro i j k l ij jk kl
    obtain ⟨x, hx, hLive⟩ := h.2.2 i j k l ij jk kl
    refine ⟨f x, ?_, ?_⟩
    · simp only [Function.comp_apply, three, tie, T.relabel_op, T.relabel_le]
      exact hx
    intro y
    obtain ⟨v, rfl⟩ := f.surjective y
    simp only [Function.comp_apply, lt, T.relabel_op, T.relabel_le]
    exact hLive v

theorem finQ {ι : Type*} [LT ι] {m : ι → α} [Finite α] (h : T.IsQ m) :
    ∃ k, ∃ T' : Table (Fin k) r, ∃ m' : ι → Fin k, T'.IsQ m' := by
  let := Fintype.ofFinite α
  exact ⟨_, _, _, T.relabel_isQ (Fintype.equivFin α) h⟩

theorem finF {ι : Type*} [LT ι] {m : ι → α} [Finite α] (h : T.IsF m) :
    ∃ k, ∃ T' : Table (Fin k) r, ∃ m' : ι → Fin k, T'.IsF m' := by
  let := Fintype.ofFinite α
  exact ⟨_, _, _, T.relabel_isF (Fintype.equivFin α) h⟩

end Table

namespace FilterAction
variable {e : α} {op : α → α → α} {A : FilterAction e op β}
    {n : ℕ} {a : Fin n → β}

/-- Consecutive trajectory windows before cutting. -/
def Windows (A : FilterAction e op β) (a : Fin n → β) : Prop :=
  ∀ i j k l : Fin n, j.val = i.val + 1 → k.val = j.val + 1 → l.val = k.val + 1 →
    ∃ x, A.Window x (a i) (a j) (a k) (a l)

/-- One generator per window. No restriction is imposed on how far apart
the selected positions are in the ambient order. -/
theorem Windows.seeds (w : A.Windows a) (cut : A.HasClip)
    (ha : StrictMono a) (ht : ∀ i, a i < A.marker) :
    ∃ S : Set α, S.Finite ∧ (∀ t ∈ S, A.Short t) ∧
      ∀ i j k l : Fin n, j.val = i.val + 1 → k.val = j.val + 1 → l.val = k.val + 1 →
        ∃ x : Rows e op S, A.Window x.val (a i) (a j) (a k) (a l) := by
  have pick (i : Fin n) : ∃ x, A.Short x ∧
      ∀ j k l : Fin n, j.val = i.val + 1 → k.val = j.val + 1 → l.val = k.val + 1 →
        A.Window x (a i) (a j) (a k) (a l) := by
    by_cases h : i.val + 3 < n
    · let b : Fin n := ⟨i.val + 1, by omega⟩
      let c : Fin n := ⟨i.val + 2, by omega⟩
      let d : Fin n := ⟨i.val + 3, h⟩
      have hb : b.val = i.val + 1 := rfl
      have hc : c.val = b.val + 1 := rfl
      have hd : d.val = c.val + 1 := rfl
      obtain ⟨x, hx⟩ := w i b c d hb hc hd
      obtain ⟨y, hy, s⟩ := hx.clip cut (ha (by omega)) (ha (by omega)) (ha (by omega)) (ht d)
      refine ⟨y, s, ?_⟩
      intro j k l hj hk hl
      rwa [show j = b by omega, show k = c by omega, show l = d by omega]
    · refine ⟨e, ?_, ?_⟩
      · rw [Short, (A.first_iff e).mpr rfl]
        exact Function.iterate_fixed (A.saturated e) 4
      · intro j k l hj hk hl
        omega
  choose f hf using pick
  refine ⟨Set.range f, Set.finite_range f, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hf i).1
  · intro i j k l ij jk kl
    exact ⟨⟨f i, .gen ⟨i, rfl⟩⟩, (hf i).2 j k l ij jk kl⟩

variable {S : Set α}

/-- Each mark occurs as the level of a term. Use the first window
for the first three positions and a window ending at each later position. -/
theorem all_positions (hn : 4 ≤ n)
    (w : ∀ i j k l : Fin n,
      j.val = i.val + 1 → k.val = j.val + 1 → l.val = k.val + 1 →
        ∃ x : Rows e op S, A.Window x.val (a i) (a j) (a k) (a l)) (i : Fin n) :
    ∃ y : Rows e op S, A.d y.val = a i := by
  by_cases h : 3 ≤ i.val
  · obtain ⟨x, hx⟩ := w ⟨i.val - 3, by omega⟩ ⟨i.val - 2, by omega⟩
      ⟨i.val - 1, by omega⟩ i (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    exact ⟨_, (orbit_window x hx).2.2.2⟩
  · obtain ⟨x, hx⟩ := w ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ rfl rfl rfl
    obtain ⟨h0,h1,h2,_⟩ := orbit_window x hx
    rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with hi|hi|hi
    · exact ⟨_, h0.trans (congrArg a (Fin.ext hi.symm))⟩
    · exact ⟨_, h1.trans (congrArg a (Fin.ext hi.symm))⟩
    · exact ⟨_, h2.trans (congrArg a (Fin.ext hi.symm))⟩

/-- With at least four marks, one table realizes all quadruples
including those of nonconsecutive marks. -/
theorem Windows.extract (w : A.Windows a) (hn : 4 ≤ n)
    (ha : StrictMono a) (ht : ∀ i, a i < A.marker)
    (cut : A.HasClip) (unit_left : ∀ y, op e y = y) (fg : FiniteGeneration e op) :
    ∃ m, ∃ T : Table (Fin m) 4, ∃ marks : Fin n → Fin m, T.IsQ marks := by
  obtain ⟨S, hs, short, win⟩ := w.seeds cut ha ht
  choose marks hm using all_positions hn win
  have hfin : Finite (Rows e op S) := fg S hs
  apply (A.table unit_left short).finQ (m := marks)
  apply Table.q_of_consecutive
  · refine ⟨?_, ?_⟩
    · intro i
      apply (lt_iff unit_left short _ _).mpr
      rw [hm]
      exact (ht i).trans_eq ((A.first_iff _).mpr rfl).symm
    · intro i j ij
      apply (lt_iff unit_left short _ _).mpr
      rw [hm, hm]
      exact ha ij
  · intro i j k l ij jk kl
    obtain ⟨x, hx⟩ := win i j k l ij jk kl
    obtain ⟨hi, hj, hk, hl⟩ := orbit_window x hx
    refine ⟨x, ⟨(tie_iff unit_left short _ _).mpr (hi.trans (hm i).symm),
      (tie_iff unit_left short _ _).mpr (hj.trans (hm j).symm),
      (tie_iff unit_left short _ _).mpr (hk.trans (hm k).symm)⟩,
      (tie_iff unit_left short _ _).mpr (hl.trans (hm l).symm)⟩

end FilterAction

/-- U1 + U3, including thinning to requests with fewer than four marks.
The hypotheses still require the hierarchy, clipping, and long windows. -/
theorem FilterFamily.extract {ι : Type w} {B : ι → Type u}
    (F : FilterFamily ι B) (i : ι) (A : FilterAction (F.e i) (F.op i) β)
    (cut : A.HasClip) {n : ℕ} (hn : 4 ≤ n) (a : Fin n → β) (ha : StrictMono a)
    (ht : ∀ j, a j < A.marker) (windows : A.Windows a) {k : ℕ} (hk : k ≤ n) :
    ∃ m, ∃ T : Table (Fin m) 4, ∃ marks : Fin k → Fin m, T.IsQ marks := by
  obtain ⟨m, T, b, h⟩ := windows.extract hn ha ht cut (F.unit_left i) (F.finiteGeneration i)
  refine ⟨m, T, b ∘ Fin.castLE hk, ⟨fun j => h.1.1 _, fun j l jl => h.1.2 _ _ jl⟩, ?_⟩
  intro p q r s pq qr rs
  exact h.2 _ _ _ _ pq qr rs

namespace FilterAction
variable {e : α} {op : α → α → α} {A : FilterAction e op β}
    {a b c : β}

/-- The window formula W of U3, indexed by the number of windows.
There are three more positions than windows. The values of f after
the final position have no significance. -/
def Ends (A : FilterAction e op β) (r : ℕ) (a b c : β) : Prop :=
  c < A.marker ∧ ∃ f : ℕ → β,
    (∀ i j, i < j → j < r + 3 → f i < f j) ∧
    (∀ i, i < r → ∃ x, A.Window x (f i) (f (i+1)) (f (i+2)) (f (i+3))) ∧
    f r = a ∧ f (r+1) = b ∧ f (r+2) = c

theorem Ends.start (ab : a < b) (bc : b < c) (ct : c < A.marker) : A.Ends 0 a b c := by
  refine ⟨ct, fun i => if i = 0 then a else if i = 1 then b else c, ?_, ?_, rfl, rfl, rfl⟩
  · intro i j h h'
    dsimp only
    split_ifs
    all_goals first | omega | exact ab.trans bc
  · intro i hi
    omega

variable {α' : Type*} {γ : Type*} [LinearOrder γ]
    {e' : α'} {op' : α' → α' → α'} {B : FilterAction e' op' γ}
    {p : β → γ} {d : γ}

/-- A copy of the old labels in the larger width. Only values
that were visible at the original width are prescribed. -/
structure Padding (A : FilterAction e op β) (B : FilterAction e' op' γ)
    (p : β → γ) where
  labels : α → α'
  strict : StrictMono p
  first : ∀ x, A.d x < A.marker → B.d (labels x) = p (A.d x)
  visible : ∀ x i, i < A.marker → A.act x i < A.marker →
    B.act (labels x) (p i) = p (A.act x i)

theorem Padding.window (P : Padding A B p) {t : β} {x : α} (w : A.Window x a b c t)
    (atop : a < A.marker) (btop : b < A.marker)
    (ctop : c < A.marker) (ttop : t < A.marker) :
    B.Window (P.labels x) (p a) (p b) (p c) (p t) := by
  obtain ⟨dx,h1,h2,h3⟩ := w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [P.first x (dx ▸ atop), dx]
  · rw [P.visible x a atop (h1 ▸ btop), h1]
  · rw [P.visible x b btop (h2 ▸ ctop), h2]
  · rw [P.visible x c ctop (h3 ▸ ttop), h3]

theorem Ends.extend {r : ℕ} (w : A.Ends r a b c) (P : Padding A B p)
    (cd : p c < d) (dt : d < B.marker)
    (last : ∃ z, B.Window z (p a) (p b) (p c) d) :
    B.Ends (r+1) (p b) (p c) d := by
  obtain ⟨ct, f, h, wins, fa, fb, fc⟩ := w
  have top (i : ℕ) (hi : i < r+3) : f i < A.marker := by
    have hle : f i ≤ c := by
      by_cases H : i = r+2
      · rw [H, fc]
      · exact ((h i (r+2) (by omega) (by omega)).trans_eq fc).le
    exact hle.trans_lt ct
  refine ⟨dt, fun i => if i < r+3 then p (f i) else d, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro i j hij hj
    rw [ite_eq_left (show i < r+3 by omega)]
    split
    · exact P.strict (h _ _ hij (by omega))
    · by_cases hi : i = r+2
      · rwa [hi, fc]
      · exact (P.strict ((h i (r+2) (by omega) (by omega)).trans_eq fc)).trans cd
  · intro i hi
    rw [ite_eq_left (show i < r+3 by omega), ite_eq_left (show i+1 < r+3 by omega),
      ite_eq_left (show i+2 < r+3 by omega)]
    by_cases hl : i = r
    · rw [hl, fa, fb, fc, ite_eq_right (lt_irrefl _)]
      exact last
    rw [ite_eq_left (show i+3 < r+3 by omega)]
    obtain ⟨x, hx⟩ := wins i (by omega)
    exact ⟨_, P.window hx (top _ (by omega)) (top _ (by omega))
      (top _ (by omega)) (top _ (by omega))⟩
  · rw [ite_eq_left (show r+1 < r+3 by omega), fb]
  · rw [ite_eq_left (show r+1+1 < r+3 by omega), fc]
  · rw [ite_eq_right (lt_irrefl _)]

/-- Every extension uses the same padding, one fixed new row and
reflection of just the window statement. -/
theorem Ends.of_reflection (P : Padding A B p)
    (ab : a < b) (bc : b < c) (ct : c < A.marker)
    (cd : p c < d) (dt : d < B.marker)
    (last : ∃ z, B.Window z (p a) (p b) (p c) d)
    (reflect : ∀ r, B.Ends r (p b) (p c) d → A.Ends r a b c)
    (r : ℕ) : A.Ends r a b c := by
  induction r with
  | zero => exact Ends.start ab bc ct
  | succ r ih => exact reflect _ (ih.extend P cd dt last)

theorem Ends.windows {r : ℕ} (w : A.Ends r a b c) :
    ∃ m : Fin (r+3) → β, StrictMono m ∧ (∀ i, m i < A.marker) ∧ A.Windows m := by
  obtain ⟨ct, f, h, wins, _, _, fc⟩ := w
  refine ⟨fun i => f i.val, fun _ j hij => h _ _ hij j.isLt, ?_, ?_⟩
  · intro i
    dsimp only
    by_cases H : i.val = r+2
    · rwa [H, fc]
    exact ((h i.val (r+2) (by omega) (by omega)).trans_eq fc).trans ct
  · intro i j k l hj hk hl
    dsimp only
    rw [hl, hk, hj]
    exact wins i.val (by omega)

end FilterAction

/-- U3 from the precise algebraic and reflection data of U1–U2.
The order types need not agree between the two widths. This is an
external extraction theorem and does not assert existence of the
family or derive the one-formula reflection hypothesis from H(2). -/
theorem FilterFamily.extract_of_reflection {ι : Type w} {X : ι → Type u}
    (F : FilterFamily ι X) (i : ι) (A : FilterAction (F.e i) (F.op i) β)
    (cuts : A.HasCuts) {α' γ : Type*} [LinearOrder γ]
    {e' : α'} {op' : α' → α' → α'} {B : FilterAction e' op' γ}
    {p : β → γ} {a b c : β} {d : γ}
    (P : FilterAction.Padding A B p)
    (ab : a < b) (bc : b < c) (ct : c < A.marker)
    (cd : p c < d) (dt : d < B.marker)
    (last : ∃ z, B.Window z (p a) (p b) (p c) d)
    (reflect : ∀ r, B.Ends r (p b) (p c) d → A.Ends r a b c)
    (k : ℕ) : ∃ m, ∃ T : Table (Fin m) 4, ∃ marks : Fin k → Fin m, T.IsQ marks := by
  have w := FilterAction.Ends.of_reflection P ab bc ct cd dt last reflect (k + 1)
  obtain ⟨f, hf, ht, win⟩ := w.windows
  exact F.extract i A (A.clip_of_cuts cuts) (by omega) f hf ht win (by omega)

end Cardinals.Triples
