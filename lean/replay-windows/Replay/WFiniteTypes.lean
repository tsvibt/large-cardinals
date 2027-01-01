module
public import Replay.WTypeReflection

@[expose] public section

/-! From reflection with one literal name to the full type over a
rank. The same critical point and the same map work for any finite
number of low constants, allowing repeated names and overwrites. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
namespace Types

def width : Form → ℕ
  | .bot => 0
  | .eq i j | .mem i j => i+j+1
  | .imp f g => width f + width g
  | .all _ f => width f

variable {D : Type} {R : D → D → Prop}

theorem outside (R : D → D → Prop) (f : Form) (s t : ℕ → D)
    (same : ∀ i, i < width f → s i = t i) : f.eval R s ↔ f.eval R t := by
  induction f generalizing s t with
  | bot => rfl
  | eq i j | mem i j =>
    simp only [width] at same
    rw [Form.eval,Form.eval,same i (by omega),same j (by omega)]
  | imp a b ih jh =>
    rw [width] at same
    rw [Form.eval,Form.eval,ih s t (fun i hi => same i (by omega)),
      jh s t (fun i hi => same i (by omega))]
  | all j _ ih =>
    apply forall_congr'
    intro x
    apply ih
    intro i hi
    simp only [assign,same i hi]

/-- Use slot j as a temporary name. At the end restore slot zero
to the first component and put the second at i. -/
def splitPair (i j : ℕ) (f : Form) : Form :=
  .all j (.all i (.imp (pair j i 0 (j+1)) (.all 0 (.imp (.eq 0 j) f))))

theorem split_eval {i j : ℕ} (f : Form) (s : ℕ → D) {x y z : D} (p : Pair R x y z)
    (hi : 0 < i) (hj : i < j) (fresh : width f ≤ j) :
    (splitPair i j f).eval R (assign s 0 z) ↔ f.eval R (assign (assign s i y) 0 x) := by
  let g := fun a b => assign (assign (assign s 0 z) j a) i b
  have e (a b) : (pair j i 0 (j+1)).eval R (g a b) ↔ Pair R a b z := by
    rw [pair_eval _ _ (by omega) (by omega) (by omega)]
    simp [g,assign,show j ≠ i by omega,show 0 ≠ i by omega,show 0 ≠ j by omega]
  have h (a b c) : (.eq 0 j : Form).eval R (assign (g a b) 0 c) ↔ c = a := by
    simp [Form.eval,g,assign,show j ≠ 0 by omega,show j ≠ i by omega]
  have eq : f.eval R (assign (g x y) 0 x) ↔ f.eval R (assign (assign s i y) 0 x) := by
    apply outside
    intro k hk
    by_cases kz : k = 0
    · simp [assign,kz]
    simp [g,assign,kz,show k ≠ j by omega]
  change (∀ a b, (pair j i 0 (j+1)).eval R (g a b) →
    ∀ c, (.eq 0 j : Form).eval R (assign (g a b) 0 c) → f.eval R (assign (g a b) 0 c)) ↔ _
  constructor
  · exact fun u => eq.mp (u x y ((e x y).mpr p) x ((h x y x).mpr rfl))
  intro u a b hp c hc
  obtain ⟨rfl,rfl⟩ := ((e a b).mp hp).inj p
  have ce := (h _ _ _).mp hc
  subst c
  exact eq.mpr u

variable {v u m : D}

/-- Low pairs exist in the domain, and the exact same pair exists in
the target. We use a limit rank to allow any finite tuple length. -/
theorem pair_closed {a : D} (Z : Sets.Axioms R) (la : Level R a v) (lim : LimitOrd R a)
    {x y : D} (hx : R x v) (hy : R y v) : ∃ z, R z v ∧ Pair R x y z := by
  obtain ⟨i,ia,s,li,xs⟩ := (la.limit Z lim _).mp hx
  obtain ⟨j,ja,t,lj,yt⟩ := (la.limit Z lim _).mp hy
  obtain ⟨k,ka,ik,jk⟩ := higher_strength lim ia ja
  obtain ⟨l,lk,_⟩ := level_exists_unique Z (la.1.mem ka)
  obtain ⟨h,ha,kh⟩ := lim.2.2 k ka
  obtain ⟨w,lh,_⟩ := level_exists_unique Z (la.1.mem ha)
  obtain ⟨z,p⟩ := pair_exists Z x y
  exact ⟨z,pair_level Z lk lh la kh ha (li.mono Z lk (lk.1.1 _ ik) _ xs)
    (lj.mono Z lk (lk.1.1 _ jk) _ yt) p,p⟩

def Agree (R : D → D → Prop) (v : D) {u m : D}
    (s : ℕ → Points R u) (t : ℕ → Points R m) :=
  ∀ (x : Points R u) (y : Points R m), R x.val v → x.val = y.val →
    ∀ f : Form, f.eval (induced R u) (assign s 0 x) ↔ f.eval (induced R m) (assign t 0 y)

variable {s : ℕ → Points R u} {t : ℕ → Points R m}

theorem Agree.add {a : D} (h : Agree R v s t) (Z : Sets.Axioms R)
    (la : Level R a v) (lim : LimitOrd R a) (tu : TransitiveSet R u) (tm : TransitiveSet R m)
    (vu : SubsetOf R v u) (vm : SubsetOf R v m)
    (i : ℕ) (p : Points R u) (q : Points R m) (hp : R p.val v) (pq : p.val = q.val) :
    Agree R v (assign s i p) (assign t i q) := by
  intro x y hx xy f
  by_cases hi : i = 0
  · subst i
    have a : assign (assign s 0 p) 0 x = assign s 0 x := by
      funext n
      cases n <;> rfl
    have b : assign (assign t 0 q) 0 y = assign t 0 y := by
      funext n
      cases n <;> rfl
    rw [a,b]
    exact h x y hx xy f
  obtain ⟨z,hz,e⟩ := pair_closed Z la lim hx hp
  let z₁ : Points R u := ⟨z,vu z hz⟩
  let z₂ : Points R m := ⟨z,vm z hz⟩
  have a := (induced_pair tu x p z₁).mpr e
  have b := (induced_pair tm y q z₂).mpr (by rw [← xy,← pq]; exact e)
  let j := width f + i + 1
  have ij : i < j := by unfold j; omega
  have fj : width f ≤ j := by unfold j; omega
  exact (split_eval f s a (Nat.pos_of_ne_zero hi) ij fj).symm.trans
    ((h z₁ z₂ hz rfl (splitPair i j f)).trans
      (split_eval f t b (Nat.pos_of_ne_zero hi) ij fj))

/-- Apply the same finite list of assignments on both sides. A low
parameter is a member of v itself, independent of the embedding. -/
def update (inc : SubsetOf R v u) (s : ℕ → Points R u) :
    List (ℕ × Points R v) → ℕ → Points R u
  | [] => s
  | (i,x) :: l => assign (update inc s l) i ⟨x.val,inc _ x.property⟩

theorem Agree.many {a w : D} (h : Agree R v s t) (Z : Sets.Axioms R)
    (la : Level R a v) (lim : LimitOrd R a) (tu : TransitiveSet R u) (tm : TransitiveSet R m)
    (vu : SubsetOf R v u) (vm : SubsetOf R v m) (wv : SubsetOf R w v)
    (l : List (ℕ × Points R w)) :
    Agree R v (update (fun x hx => vu x (wv x hx)) s l)
      (update (fun x hx => vm x (wv x hx)) t l) := by
  induction l with
  | nil => exact h
  | cons e l ih =>
    obtain ⟨i,p⟩ := e
    exact ih.add Z la lim tu tm vu vm i _ _ (wv _ p.property) rfl

end Types

variable {D : Type} {R : D → D → Prop} {d b t u : D}

theorem Woodin.limit_above (wd : Woodin R d) (Z : Sets.Axioms R) (bd : R b d) :
    ∃ k, R b k ∧ R k d ∧ LimitOrd R k := by
  obtain ⟨l,ld,_⟩ := wd.2.2.2
  obtain ⟨A,e⟩ := Z.pairing b b
  have bl := (ld.ordinals Z (ld.1.mem bd)).mpr bd
  have sub : SubsetOf R A l := by
    intro x hx
    rcases (e _).mp hx with rfl|rfl <;> exact bl
  obtain ⟨k,kd,_,lim,_,_,segments⟩ := wd.segments Z ld sub
  obtain ⟨a,_,ad,_,ba,_,_,_,_,_,_,S⟩ := segments b bd
  exact ⟨k,S.above_singleton Z e ba ld.1 kd ad,kd,lim⟩

/-- The same segment reflects the whole type with any finite list
of literal constants below the requested rank. Zero is reserved for
one additional literal name. All other free slots can use the given
environment of high parameters. -/
theorem Woodin.finite_types (wd : Woodin R d) (M : FullRank R) (bd : R b d)
    (dt : R d t) (lu : Level R t u) (s : ℕ → Points R u) :
    ∃ k, R b k ∧ R k d ∧ Measurable R k ∧
      ∀ i, R i d → R k i → ∀ v, Level R i v →
        ∃ A a w m j, ∃ φ : Points R u → Points R m,
          Segment R A k a t u w m j φ ∧ R i a ∧ R a d ∧
          ∃ (vu : SubsetOf R v u) (vm : SubsetOf R v m),
            ∀ l : List (ℕ × Points R v),
              Types.Agree R v (Types.update vu s l) (Types.update vm (φ ∘ s) l) := by
  have Z := M.axioms
  obtain ⟨k,bk,kd,mk,refl⟩ := wd.type_reflection M bd dt lu s
  refine ⟨k,bk,kd,mk,?_⟩
  intro i id' ki v li
  obtain ⟨h,ih,hd,lim⟩ := wd.limit_above Z id'
  obtain ⟨p,lh,_⟩ := level_exists_unique Z lim.1
  obtain ⟨A,a,w,m,j,φ,S,ha,ad,pm,agree⟩ := refl h hd (lim.1.1 _ ih _ ki) p lh
  have ht := lu.1.1 _ dt _ hd
  have pu := lh.mono Z lu (lu.1.1 _ ht)
  have vp := li.mono Z lh (lh.1.1 _ ih)
  have high : Types.Agree R p s (φ ∘ s) := by
    intro x y hx xy
    obtain ⟨z,xz,e⟩ := agree x hx
    have eq : z = y := Subtype.ext (xz.symm.trans xy)
    rwa [← eq]
  refine ⟨A,a,w,m,j,φ,S,S.strength.1.1 _ ha _ ih,ad,
    fun x hx => pu _ (vp x hx),fun x hx => pm _ (vp x hx),?_⟩
  intro l x y hx xy
  exact high.many Z lh lim (lu.transitive Z) S.target pu pm vp l x y (vp _ hx) xy

end Replay.Refutation.Hilbert.W
