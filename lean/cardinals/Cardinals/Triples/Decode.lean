module

public import Cardinals.Triples.Codes
public import Cardinals.Triples.Algebra

/-! Move between the bounded arithmetic test and tables on arbitrary label types.
An internally finite carrier need not be finite in Lean. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code
open IsMapping
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

abbrev Labels (s : V) := {x : V // x ∈ s}
abbrev Idx (n : V) := {i : V // i < n}

variable {q : Bool} {g e s m n : V}

def Valid.product (h : Valid q g e s) (x y : Labels s) : Labels s :=
  ⟨op g x y, (h.2.2.1 x x.property y y.property).1⟩

theorem Valid.compare (h : Valid q g e s) (x y : Labels s) :
    (h.product x)^[exponent q] y = (⟨e, h.1⟩ : Labels s) ↔ cmp q g e x y := by
  have it : ∀ r : ℕ, ((h.product x)^[r] y).val = (op g x.val)^[r] y.val := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (op g x.val) ih
  rw [Subtype.ext_iff, it]
  rfl

def Valid.table (h : Valid q g e s) : Table (Labels s) (exponent q) where
  e := ⟨e, h.1⟩
  op := h.product
  unit_left x := Subtype.ext (h.2.1 x x.property).1.symm
  zero_right x := Subtype.ext (h.2.1 x x.property).2.1.symm
  ld x y z := Subtype.ext (h.2.2.2 x x.property y y.property z z.property).1
  refl x := (h.compare x x).mpr (h.2.1 x x.property).2.2
  trans {x y z} a b := (h.compare x z).mpr
    ((h.2.2.2 x x.property y y.property z z.property).2
      ((h.compare x y).mp a) ((h.compare y z).mp b))
  total x y := (h.2.2.1 x x.property y y.property).2.imp
    (h.compare x y).mpr (h.compare y x).mpr

def Marks.read (h : Marks q g e s m n) (i : Idx n) : Labels s :=
  ⟨zget m i, (h.1 i i.property).1⟩

/-- An exact presentation of a table on an internal finite set. -/
structure Rep {α : Type*} (T : Table α (exponent q)) (f : α → V) (g e s : V) : Prop where
  inj : Function.Injective f
  carrier : ∀ z, z ∈ s ↔ ∃ x, f x = z
  unit : f T.e = e
  mul : ∀ x y, f (T.op x y) = op g (f x) (f y)

theorem Valid.rep (h : Valid q g e s) : Rep h.table Subtype.val g e s where
  inj := Subtype.val_injective
  carrier z := ⟨fun hz => ⟨⟨z,hz⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.property⟩
  unit := rfl
  mul _ _ := rfl

namespace Rep
variable {α : Type*} {T : Table α (exponent q)} {f : α → V}
  (h : Rep T f g e s)
include h

theorem mem (x : α) : f x ∈ s := (h.carrier _).mpr ⟨x,rfl⟩

theorem le (x y : α) : cmp q g e (f x) (f y) ↔ T.le x y := by
  have it : ∀ r : ℕ, f ((T.op x)^[r] y) = (op g (f x))^[r] (f y) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h.mul, ih]
  unfold cmp Table.le
  rw [← it, ← h.unit, h.inj.eq_iff]

theorem tied (x y : α) : ties q g e (f x) (f y) ↔ T.tie x y :=
  and_congr (h.le _ _) (h.le _ _)

theorem valid : Valid q g e s := by
  refine ⟨h.unit ▸ h.mem T.e, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := (h.carrier z).mp hz
    rw [← h.unit, ← h.mul, ← h.mul, T.unit_left, T.zero_right, h.unit]
    exact ⟨rfl,rfl,(h.le _ _).mpr (T.le_refl _)⟩
  · intro a ha b hb
    obtain ⟨x,rfl⟩ := (h.carrier a).mp ha
    obtain ⟨y,rfl⟩ := (h.carrier b).mp hb
    rw [← h.mul, h.le, h.le]
    exact ⟨h.mem _, T.total x y⟩
  · intro a ha b hb c hc
    obtain ⟨x,rfl⟩ := (h.carrier a).mp ha
    obtain ⟨y,rfl⟩ := (h.carrier b).mp hb
    obtain ⟨z,rfl⟩ := (h.carrier c).mp hc
    simp only [LD, ← h.mul, h.le]
    exact ⟨congrArg f (T.ld x y z), fun a b => T.le_trans a b⟩

variable {p : Idx n → α} (hp : ∀ i : Idx n, zget m i = f (p i))
include hp

theorem marks : Marks q g e s m n ↔ T.Marked p := by
  constructor
  · intro H
    constructor
    · intro i
      have u := (H.1 i i.property).2
      rw [hp i] at u
      intro v
      have w := (h.le T.e (p i)).mpr v
      rw [h.unit] at w
      exact u w
    · intro i j ij
      have u := H.2 i i.property j j.property ij
      rw [hp i, hp j, h.le] at u
      exact u
  · intro H
    constructor
    · intro i hi
      let a : Idx n := ⟨i,hi⟩
      rw [show zget m i = f (p a) from hp a]
      refine ⟨h.mem _, fun v => H.1 a ((h.le _ _).mp ?_)⟩
      rwa [h.unit]
    · intro i hi j hj hij
      let a : Idx n := ⟨i,hi⟩
      let b : Idx n := ⟨j,hj⟩
      rw [show zget m i = f (p a) from hp a, show zget m j = f (p b) from hp b, h.le]
      exact H.2 a b hij

theorem triple (x : α) (i j k : Idx n) :
    Triple q g e m (f x) i j k ↔ T.three x (p i) (p j) (p k) := by
  simp only [Triple, hp, ← h.mul, h.tied, Table.three]

end Rep

/-- A common statement of the two marked requirements. -/
def Spec {α : Type*} {r : ℕ} {ι : Type*} [LT ι] (q : Bool) (T : Table α r) (p : ι → α) :=
  if q then T.IsQ p else T.IsF p

namespace Rep
variable {α : Type*} {T : Table α (exponent q)} {f : α → V}
  (h : Rep T f g e s)

include h in
theorem fourth (x a b : α) :
    Fourth q g e s (f x) (f a) (f b) ↔
      (if q then T.tie (T.op x (T.op x (T.op x x))) b else T.live x a b) := by
  cases q
  · simp only [Fourth, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro H y hy
      have t := H (f y) (h.mem y)
      rw [h.le, ← h.mul, h.le] at t
      exact t hy
    · intro H v hv
      obtain ⟨y,rfl⟩ := (h.carrier v).mp hv
      rw [h.le, ← h.mul, h.le]
      exact H y
  · simp only [Fourth, ↓reduceIte, ← h.mul, h.tied]

variable {p : Idx n → α} (hp : ∀ i : Idx n, zget m i = f (p i))
include h hp

theorem quads : Quads q g e s m n ↔
    ∀ i j k l, i < j → j < k → k < l → ∃ x, T.three x (p i) (p j) (p k) ∧
      (if q then T.tie (T.op x (T.op x (T.op x x))) (p l) else T.live x (p k) (p l)) := by
  constructor
  · intro H i j k l ij jk kl
    obtain ⟨v,hv,t,u⟩ := H i i.property j j.property k k.property l l.property ij jk kl
    obtain ⟨x,rfl⟩ := (h.carrier v).mp hv
    rw [hp k, hp l] at u
    exact ⟨x,(h.triple hp x i j k).mp t,(h.fourth _ _ _).mp u⟩
  · intro H i hi j hj k hk l hl ij jk kl
    obtain ⟨x,t,u⟩ := H ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨l,hl⟩ ij jk kl
    refine ⟨f x, h.mem _, (h.triple hp x ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩).mpr t, ?_⟩
    rw [show zget m k = _ from hp ⟨k,hk⟩, show zget m l = _ from hp ⟨l,hl⟩]
    exact (h.fourth _ _ _).mpr u

theorem data : Data q g e s m n ↔ Spec q T p := by
  have mz := h.marks hp
  have qz := h.quads hp
  have val := h.valid
  cases q
  · have tz : TripleRule g e s m n ↔
        ∀ i j k, i < j → j < k → ∃ x, T.three x (p i) (p j) (p k) := by
      constructor
      · intro H i j k ij jk
        obtain ⟨v,hv,u⟩ := H i i.property j j.property k k.property ij jk
        obtain ⟨x,rfl⟩ := (h.carrier v).mp hv
        exact ⟨x, (h.triple hp x i j k).mp u⟩
      · intro H i hi j hj k hk ij jk
        obtain ⟨x,u⟩ := H ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ij jk
        exact ⟨f x, h.mem x, (h.triple hp x ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩).mpr u⟩
    simp only [Data, Spec, Table.IsF, val, true_and, Bool.false_eq_true, ↓reduceIte,
      mz, qz, tz]
  · simp only [Data, Spec, Table.IsQ, Table.four, val, true_and, ↓reduceIte, mz, qz]

end Rep

theorem Data.spec (H : Data q g e s m n) : Spec q H.1.table H.2.1.read :=
  (H.1.rep.data (p := H.2.1.read) (m := m) (fun _ => rfl)).mp H

theorem Data.bound (H : Data q g e s m n) : ∃ w, Check q n w := by
  let b := max (max g e) (max s m)
  refine ⟨b + 1, g, ?_, e, ?_, s, ?_, m, ?_, H⟩ <;>
    apply lt_of_le_of_lt _ (show b < b + 1 by simp)
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

end Cardinals.Triples.Code
end
