module
public import Replay.WMarked
public import Replay.FullMeasure

@[expose] public section

/-! Type reflection for the rank-segment presentation. In the target
we keep a low parameter literally unchanged and move the other names.
Ordinary elementarity would move every parameter. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
namespace Types
variable {D : Type}

/-- Reserve two slots for the type and a formula index. -/
def lift : Form → Form
  | .bot => .bot
  | .eq i j => .eq (i+2) (j+2)
  | .mem i j => .mem (i+2) (j+2)
  | .imp f g => .imp (lift f) (lift g)
  | .all i f => .all (i+2) (lift f)

def skip (s : ℕ → D) (i : ℕ) := s (i+2)

theorem skip_assign (s : ℕ → D) (i : ℕ) (x : D) :
    skip (assign s (i+2) x) = assign (skip s) i x := by
  funext j
  simp [skip,assign]

theorem lift_eval (R : D → D → Prop) (f : Form) (s : ℕ → D) :
    (lift f).eval R s ↔ f.eval R (skip s) := by
  induction f generalizing s with
  | bot | eq | mem => rfl
  | imp _ _ ih jh => simp only [lift,Form.eval,ih,jh]
  | all i f ih =>
    simp only [lift,Form.eval,ih,skip_assign]

def package (a b : D) (s : ℕ → D) : ℕ → D
  | 0 => a
  | 1 => b
  | n+2 => s n

def reads (f : Form) : Form := .all 2 (.imp (app 0 1 2 3) (lift f))

theorem reads_eval (R : D → D → Prop) (a b : D) (s : ℕ → D) (f : Form) :
    (reads f).eval R (package a b s) ↔ ∀ x, App R a b x → f.eval R (assign s 0 x) := by
  change (∀ x, (app 0 1 2 3).eval R (assign (package a b s) (0+2) x) →
      (lift f).eval R (assign (package a b s) (0+2) x)) ↔ _
  apply forall_congr'
  intro x
  rw [app_eval _ _ (by decide) (by decide) (by decide),lift_eval,skip_assign]
  simp only [assign_same]
  rfl

variable {R : D → D → Prop} {o u v w k A t a h i b d l m j : D}

/-- Truth for all standard formulas with an arbitrary environment of
high parameters. The tagged pair must itself be below the Woodin. -/
def Table (R : D → D → Prop) (l A : D) {o u : D}
    (ν : ℕ → Points R o) (s : ℕ → Points R u) : Prop :=
  ∀ z, R z A ↔ R z l ∧ ∃ (f : Form) (x : Points R u),
    Pair R (ν f.code).val x.val z ∧ f.eval (induced R u) (assign s 0 x)

theorem table_exists (M : FullRank R) (l : D) (ν : ℕ → Points R o) (s : ℕ → Points R u) :
    ∃ A, SubsetOf R A l ∧ Table R l A ν s := by
  obtain ⟨A,ha⟩ := M.full l (fun z => ∃ (f : Form) (x : Points R u),
    Pair R (ν f.code).val x.val z ∧ f.eval (induced R u) (assign s 0 x))
  exact ⟨A,fun z hz => ((ha z).mp hz).1,ha⟩

variable {s : ℕ → Points R u} {ν : ℕ → Points R o} {φ : Points R u → Points R m}

theorem Table.true_of_app (T : Table R l A ν s) (inj : Function.Injective ν)
    (f : Form) (x : Points R u) (hx : App R A (ν f.code).val x.val) :
    f.eval (induced R u) (assign s 0 x) := by
  obtain ⟨z,hz,p⟩ := hx
  obtain ⟨_,g,y,q,hy⟩ := (T z).mp hz
  obtain ⟨e,b⟩ := p.inj q
  have fg := Form.injective (inj (Subtype.ext e))
  have xy : x = y := Subtype.ext b
  rwa [fg,xy]

/-- Transfer the implication "a positive entry entails truth" as a
single standard formula. Transporting the negative formula supplies
the reverse implication without requiring surjectivity of φ. -/
theorem Table.transfer (T : Table R l A ν s) (inj : Function.Injective ν)
    (Z : Sets.Axioms R) (S : Segment R A k a t u v m j φ)
    (ok : R o k) (od : Ordinal R d) (kd : R k d) (f : Form)
    (y : Points R m) (hy : App R (φ ⟨A,S.parameter⟩).val (ν f.code).val y.val) :
    f.eval (induced R m) (assign (φ ∘ s) 0 y) := by
  obtain ⟨nu,fix⟩ := S.fixes (ν f.code).val ((od.mem kd).1 o ok _ (ν f.code).property)
  let n : Points R u := ⟨(ν f.code).val,nu⟩
  let p : Points R u := ⟨A,S.parameter⟩
  have src : (reads f).eval (induced R u) (package p n s) :=
    (reads_eval _ _ _ _ _).mpr fun x hx =>
      T.true_of_app inj f x ((induced_app (S.source.transitive Z) p n x).mp hx)
  have target := (S.elementary _ _).mp src
  have eq : φ ∘ package p n s = package (φ p) (φ n) (φ ∘ s) := by
    funext q
    cases q with
    | zero => rfl
    | succ q => cases q <;> rfl
  rw [eq,reads_eval] at target
  apply target y
  apply (induced_app S.target _ _ _).mpr
  have en : (φ n).val = (ν f.code).val := fix
  rwa [en]

theorem Table.reflect (T : Table R l A ν s) (inj : Function.Injective ν)
    (Z : Sets.Axioms R) (S : Segment R A k a t u v m j φ)
    (ld : Level R d l) (ok : R o k) (ki : R k i) (li : Level R i b)
    (lh : Level R h w) (ih : R i h) (ha : R h a) (ad : R a d)
    (x : Points R u) (y : Points R m) (xy : x.val = y.val) (xb : R x.val b) (f : Form) :
    f.eval (induced R u) (assign s 0 x) ↔ f.eval (induced R m) (assign (φ ∘ s) 0 y) := by
  have id' := ld.1.1 _ ad _ (S.strength.1.1 _ ha _ ih)
  have kd := ld.1.1 _ id' _ ki
  have oi := li.1.1 _ ki _ ok
  have go (g : Form) (h : g.eval (induced R u) (assign s 0 x)) :
      g.eval (induced R m) (assign (φ ∘ s) 0 y) := by
    have ni := li.1.1 _ oi _ (ν g.code).property
    have nb := (li.ordinals Z (li.1.mem ni)).mpr ni
    obtain ⟨z,p⟩ := pair_exists Z (ν g.code).val x.val
    have zv := pair_level Z li lh S.strength ih ha nb xb p
    have zl := S.strength.mono Z ld (ld.1.1 _ ad) _ zv
    have za := (T z).mpr ⟨zl,g,x,p,h⟩
    apply T.transfer inj Z S ok ld.1 kd g y
    exact ⟨z,(S.agreement z zv).mp za,by rw [← xy]; exact p⟩
  refine ⟨go f,fun h => Classical.byContradiction fun no => ?_⟩
  exact go (.imp f .bot) no h

end Types

variable {D : Type} {R : D → D → Prop} {d b t u : D}

/-- A segment form of reflection for arbitrary standard formulas and
one literal parameter in the requested rank. The critical point can
be chosen above any bound and before the strength is specified. The
same embedding works for every low parameter and every formula. -/
theorem Woodin.type_reflection (wd : Woodin R d) (M : FullRank R) (bd : R b d)
    (dt : R d t) (lu : Level R t u) (s : ℕ → Points R u) :
    ∃ k, R b k ∧ R k d ∧ Measurable R k ∧
      ∀ i, R i d → R k i → ∀ v, Level R i v →
        ∃ A a w m j, ∃ φ : Points R u → Points R m,
          Segment R A k a t u w m j φ ∧ R i a ∧ R a d ∧ SubsetOf R v m ∧
          ∀ x : Points R u, R x.val v → ∃ y : Points R m,
            x.val = y.val ∧ ∀ f : Form, f.eval (induced R u) (assign s 0 x) ↔
              f.eval (induced R m) (assign (φ ∘ s) 0 y) := by
  have Z := M.axioms
  obtain ⟨l,ld,_⟩ := wd.2.2.2
  obtain ⟨o,ho,od⟩ := wd.2.2.1
  obtain ⟨ν,inj⟩ := ho.injection Z
  obtain ⟨A,al,T⟩ := Types.table_exists M l ν s
  obtain ⟨c,cd,bc,oc⟩ := higher_strength wd.2.1 bd od
  obtain ⟨k,ck,kd,mk,seg⟩ := wd.segments_above Z ld al cd
  have ok := (ld.1.mem kd).1 _ ck _ oc
  refine ⟨k,(ld.1.mem kd).1 _ ck _ bc,kd,mk,?_⟩
  intro i id' ki v li
  obtain ⟨h,hd,ih⟩ := wd.2.1.2.2 _ id'
  obtain ⟨a,ad,ha⟩ := wd.2.1.2.2 _ hd
  have ia := (ld.1.mem ad).1 _ ha _ ih
  obtain ⟨q,lh,_⟩ := level_exists_unique Z (ld.1.mem hd)
  obtain ⟨u',w,m,j,φ,S⟩ := seg a ad ((ld.1.mem ad).1 _ ia _ ki) t lu.1 dt
  have e := S.source.unique Z lu
  subst u'
  have sub : SubsetOf R v m := fun x hx => S.contains x
    (li.mono Z S.strength (S.strength.1.1 _ ia) x hx)
  refine ⟨A,a,w,m,j,φ,S,ia,ad,sub,?_⟩
  intro x hx
  let y : Points R m := ⟨x.val,sub _ hx⟩
  exact ⟨y,rfl,T.reflect inj Z S ld ok ki li lh ih ha ad x y rfl hx⟩

end Replay.Refutation.Hilbert.W
