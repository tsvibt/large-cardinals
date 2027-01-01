module

public import Cardinals.Triples.InternalCommandsSigns

/-!
# A reading with one bound pair

Use the opposite guarded sign on a larger argument. The starting
argument need not itself be low-qualified in this definition. The
query sees two identifying coordinates and one visibility bound.

O and D are the source and target of the saved edge. L carries old
parameters, K carries one pair of arguments. The two quantified words
j and c below describe only one action on the command, since c = j ∘ w.
The quantified X permits arbitrary representatives of image levels.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.OnePair
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H h l r O D U W X Y T B p u v z : V}
    {t : Valid q g e s} {b a x y : Labels s}
    {L K : Slots t b} {R : Comparison K} {low : RankTest K 1}
    {A N : RankTest (L.prod K) r}

/-- A larger argument must be in the same cell in each component.
Transitivity is only used on three valid codes. -/
def TransitiveAt (R : Comparison K) : Prop :=
  ∀ (x : Labels s) (u v z : V), K.valid x u → K.valid x v → K.valid x z →
    R.rel x u v → R.rel x v z → R.rel x u z

/-- The consequence of the all-slot preorder used at a particular input. -/
def Rollback (R : Comparison K) (a x : Labels s) (u : V) : Prop :=
  ∀ (f : Action t b) (y : Labels s), t.table.Fix f.fn a →
    t.table.le (f.fn x) y → y ≠ t.table.e →
      R.rel y (K.push f x y u) (K.extend x y u)

/-- Monotonicity only in the argument pair. -/
def Increasing (R : Comparison K) (A : RankTest (L.prod K) r) : Prop :=
  ∀ ⦃T p u v⦄, Column t r T → L.valid (point t T 0) p →
    K.valid (point t T 0) u → K.valid (point t T 0) v →
    R.rel (point t T 0) u v → A.holds T ⟪p,u⟫ → A.holds T ⟪p,v⟫

def right (L : Slots t b) (R : Comparison K) : Comparison (L.prod K) where
  rel x u v := π₁ u = π₁ v ∧ R.rel x (π₂ u) (π₂ v)
  move f x y u v hu hv d xy vy := by
    constructor
    · simp only [Slots.push,Slots.prod,pi₁_pair,d.1]
    · simpa only [Slots.push,Slots.prod,pi₂_pair] using R.move f x y _ _ hu.2 hv.2 d.2 xy vy

theorem increasing_of_right (inc : A.Increasing (right L R)) : Increasing R A := by
  intro T p u v col hp hu hv rel test
  exact inc col ((L.prod_valid K _ p u).mpr ⟨hp,hu⟩)
    ((L.prod_valid K _ p v).mpr ⟨hp,hv⟩)
    ⟨by simp only [pi₁_pair],by simpa only [pi₂_pair] using rel⟩ test

/-- The formula sign N is opposite to the sign being read. The time of
the query is T₀. Test the matrix at X₀, *after* extending the inputs.
The command boundary is T₂, whatever the matrix rank r. -/
def Read (R : Comparison K) (low : RankTest K 1) (N : RankTest (L.prod K) r)
    (a : Labels s) (O D p T u : V) : Prop :=
  ∃ w : Action t b, t.table.Fix w.fn a ∧ w.Sends 1 O T ∧
    t.table.lt (w.fn (point t D r)) (point t T (1+1)) ∧
    ∀ (j c : Action t b), c.fn = j.fn ∘ w.fn →
      j.fn (point t T (1+1)) ≠ t.table.e →
      ∀ X, Column t r X → c.Sends r D X →
        t.table.le (j.fn (point t T 0)) (point t X 0) →
        ∀ z, K.valid (point t X 0) z → low.holds X z →
          R.rel (point t X 0) (K.push j (point t T 0) (point t X 0) u) z →
          N.holds X ⟪L.push c (point t O 0) (point t X 0) p,z⟫ → False

theorem Read.increase (read : Read R low N a O D p T u) (tr : TransitiveAt R)
    (hu : K.valid (point t T 0) u) (hv : K.valid (point t T 0) v)
    (uv : R.rel (point t T 0) u v) : Read R low N a O D p T v := by
  obtain ⟨w,fix,loc,cap,deny⟩ := read
  refine ⟨w,fix,loc,cap,?_⟩
  intro j c eq live X col send reach z hz good vz bad
  exact deny j c eq live X col send reach z hz good
    (tr _ _ _ _ (K.push_valid j hu reach col.start) (K.push_valid j hv reach col.start)
      hz (R.move j _ _ _ _ hu hv uv reach col.start) vz) bad

theorem Read.enlarge (read : Read R low N a O D p T u)
    (dst : Column t (1+1) U)
    (hu : K.valid (point t T 0) u) (up : Raised t (1+1) T U) :
    Read R low N a O D p U (K.extend (point t T 0) (point t U 0) u) := by
  obtain ⟨w,fix,loc,cap,deny⟩ := read
  have same : w.Sends 1 O U := fun i hi =>
    t.table.tie_trans (loc i hi) (up.earlier i (le_iff_lt_succ.mp hi))
  refine ⟨w,fix,same,t.table.lt_of_lt_of_le cap up.last,?_⟩
  intro j c eq live X col send reach z hz good vz bad
  have le := up.mono zero_le
  rw [K.push_extend j hu le dst.start reach col.start] at vz
  exact deny j c eq (t.table.tie_ne_of_le (j.map.le up.last) live) X col send
    (t.table.le_trans (j.map.le le) reach) z hz good vz bad

/-- Transport a word with a prescribed fixed initial segment. -/
theorem lift_word (f w : Action t b) (ba : t.table.lt b a)
    (fix : t.table.Fix w.fn a) :
    ∃ i : Action t b, t.table.Fix i.fn (f.fn a) ∧
      ∀ x, i.fn (f.fn x) = f.fn (w.fn x) := by
  obtain ⟨_,v,fr,comm⟩ := transport t f.allowed.1 w.allowed.1 fix
  exact ⟨.of_fix v fr (t.table.lt_of_lt_of_le ba (f.grows a)),fr,comm⟩

/-- Covariance of the reading under a simultaneous image. No input
comparison is needed here. The larger witness z stays at the same X. -/
theorem Read.image (read : Read R low N a O D p T u)
    (ba : t.table.lt b a) (old : Edge t r O D)
    (hp : L.valid (point t O 0) p) (hu : K.valid (point t T 0) u)
    (f : Action t b) (od : Column t r U) (toO : f.Sends r O U)
    (toD : f.Sends r D W) (dst : Column t (1+1) Y) (toT : f.Sends (1+1) T Y)
    (ir : 1 ≤ r) :
    Read R low N (f.fn a) U W (L.push f (point t O 0) (point t U 0) p)
      Y (K.push f (point t T 0) (point t Y 0) u) := by
  obtain ⟨w,fix,loc,cap,deny⟩ := read
  obtain ⟨i,fi,comm⟩ := lift_word f w ba fix
  have time : i.Sends 1 U Y := by
    intro k hk
    have eq := i.map.tie (t.table.tie_symm (toO k (hk.trans ir)))
    rw [comm] at eq
    exact t.table.tie_trans eq
      (t.table.tie_trans (f.map.tie (loc k hk)) (toT k (hk.trans le_self_add)))
  have bound := i.map.tie (t.table.tie_symm (toD r le_rfl))
  rw [comm] at bound
  have small := f.map.strict cap (toT.live dst)
  refine ⟨i,fi,time,t.table.lt_of_le_of_lt bound.1
    (t.table.lt_of_lt_of_le small (toT _ le_rfl).1),?_⟩
  intro j c eq live X col sent reach z hz good vz bad
  obtain ⟨j',hj⟩ := f.compose j
  obtain ⟨c',hc⟩ := f.compose c
  have law : c'.fn = j'.fn ∘ w.fn := by
    rw [hc,hj,eq]
    funext d
    exact congrArg j.fn (comm d)
  have vis : j'.fn (point t T (1+1)) ≠ t.table.e := by
    rw [hj]
    exact t.table.tie_ne_of_le (j.map.le (toT _ le_rfl).1) live
  have send := toD.comp sent hc
  have valid : t.table.le (c.fn (point t U 0)) (point t X 0) := by
    have le := f.map.le (t.table.le_of_lt (old.sep zero_le zero_le))
    exact t.table.le_trans (c.map.le (t.table.le_trans (toO 0 zero_le).2
      (t.table.le_trans le (toD 0 zero_le).1))) (sent 0 zero_le).1
  have transfer : t.table.le (j'.fn (point t T 0)) (point t X 0) := by
    rw [hj]
    exact t.table.le_trans (j.map.le (toT 0 zero_le).1) reach
  have ku : K.push j (point t Y 0) (point t X 0)
      (K.push f (point t T 0) (point t Y 0) u) =
      K.push j' (point t T 0) (point t X 0) u :=
    K.compose f j j' _ _ _ _ hj hu (toT 0 zero_le).1 dst.start reach col.start
  have lp : L.push c (point t U 0) (point t X 0)
      (L.push f (point t O 0) (point t U 0) p) =
      L.push c' (point t O 0) (point t X 0) p :=
    L.compose f c c' _ _ _ _ hc hp (toO 0 zero_le).1 od.start valid col.start
  rw [ku] at vz
  rw [lp] at bad
  exact deny j' c' law vis X col send transfer z hz good vz bad

/-- Pull an image source back at a common query time. No preimage
of this query or of either input is involved. -/
theorem Read.rollback_source (f : Action t b) (ff : t.table.Fix f.fn a)
    (old : Edge t r O D) (hp : L.valid (point t O 0) p)
    (od : Column t r U) (toO : f.Sends r O U) (toD : f.Sends r D W)
    (ir : 1 ≤ r)
    (read : Read R low N (f.fn a) U W (L.push f (point t O 0) (point t U 0) p) T u) :
    Read R low N a O D p T u := by
  obtain ⟨w,fix,loc,cap,deny⟩ := read
  obtain ⟨m,hm⟩ := f.compose w
  have fixed : t.table.Fix m.fn a := by
    rw [hm]
    exact (fix.mono (f.grows a)).comp ff
  have small : t.table.lt (m.fn (point t D r)) (point t T (1+1)) := by
    rw [hm]
    exact t.table.lt_of_le_of_lt (w.map.le (toD r le_rfl).1) cap
  refine ⟨m,fixed,(toO.mono ir).comp loc hm,small,?_⟩
  intro j c eq live X col sent reach z hz good vz bad
  obtain ⟨d,hd⟩ := w.compose j
  have law : c.fn = d.fn ∘ f.fn := by rw [eq,hm,hd]; rfl
  have send : d.Sends r W X := by
    intro k kr
    have mv := sent k kr
    rw [law] at mv
    exact t.table.tie_trans (d.map.tie (t.table.tie_symm (toD k kr))) mv
  have le := f.map.le (t.table.le_of_lt (old.sep zero_le zero_le))
  have valid := t.table.le_trans (d.map.le (t.table.le_trans (toO 0 zero_le).2
    (t.table.le_trans le (toD 0 zero_le).1))) (send 0 zero_le).1
  apply deny j d hd live X col send reach z hz good vz
  have lp : L.push d (point t U 0) (point t X 0)
      (L.push f (point t O 0) (point t U 0) p) =
      L.push c (point t O 0) (point t X 0) p :=
    L.compose f d c _ _ _ _ law hp (toO 0 zero_le).1 od.start valid col.start
  rwa [lp]

end Cardinals.Triples.Code.Internal.OnePair
end
