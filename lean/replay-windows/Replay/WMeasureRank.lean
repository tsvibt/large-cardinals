module
public import Replay.WSequence

@[expose] public section

/-! Rank bounds for a family of subsets of k, and absoluteness of
function application between a transitive domain and the ambient model. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
variable {D : Type} {R : D → D → Prop} {a b d k u v f i p q : D}

theorem induced_unordered (tu : TransitiveSet R u) (x y z : Points R u) :
    Unordered (induced R u) x y z ↔ Unordered R x.val y.val z.val := by
  constructor
  · intro h w
    constructor
    · intro hw
      let w' : Points R u := ⟨w,tu _ z.property _ hw⟩
      exact ((h w').mp hw).imp (congrArg Subtype.val) (congrArg Subtype.val)
    rintro (rfl|rfl)
    · exact (h x).mpr (.inl rfl)
    · exact (h y).mpr (.inr rfl)
  intro h w
  exact (h w.val).trans ⟨fun e => e.imp Subtype.ext Subtype.ext,
    fun e => e.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

theorem induced_pair (tu : TransitiveSet R u) (x y z : Points R u) :
    Pair (induced R u) x y z ↔ Pair R x.val y.val z.val := by
  constructor
  · rintro ⟨a,b,e,g,h⟩
    exact ⟨a.val,b.val,(induced_unordered tu x x a).mp e,
      (induced_unordered tu x y b).mp g,(induced_unordered tu a b z).mp h⟩
  rintro ⟨a,b,e,g,h⟩
  let s : Points R u := ⟨a,tu _ z.property a ((h _).mpr (.inl rfl))⟩
  let t : Points R u := ⟨b,tu _ z.property b ((h _).mpr (.inr rfl))⟩
  exact ⟨s,t,(induced_unordered tu x x s).mpr e,
    (induced_unordered tu x y t).mpr g,(induced_unordered tu s t z).mpr h⟩

theorem induced_app (tu : TransitiveSet R u) (g x y : Points R u) :
    App (induced R u) g x y ↔ App R g.val x.val y.val := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z.val,hz,(induced_pair tu x y z).mp h⟩
  rintro ⟨z,hz,h⟩
  let p : Points R u := ⟨z,tu _ g.property _ hz⟩
  exact ⟨p,hz,(induced_pair tu x y p).mpr h⟩

theorem Level.subset_mem (l : Level R d u) (Z : Sets.Axioms R)
    (hb : R b u) (s : SubsetOf R a b) : R a u := by
  obtain ⟨j,hj,w,hw,e⟩ := (l.recursion Z _).mp hb
  exact (l.recursion Z _).mpr ⟨j,hj,w,hw,fun x hx => e x (s x hx)⟩

theorem unordered_inside (e : Unordered R a b p) (l : Level R i u)
    (Z : Sets.Axioms R) (h : R d i) (t : Level R d v)
    (ha : R a v) (hb : R b v) : R p u := by
  refine (l.recursion Z _).mpr ⟨d,h,v,t,fun x hx => ?_⟩
  rcases (e x).mp hx with rfl|rfl
  · exact ha
  exact hb

/-- Four increases inside d leave room for all the pairs of the
graph and the graph itself. There is no external finiteness premise. -/
theorem family_inside (Z : Sets.Axioms R) (hd : LimitOrd R d) (kd : R k d)
    (l : Level R d u) (ik : R i k) (hf : FunTo R f i q)
    (hq : ∀ y, R y q → SubsetOf R y k) : R f u := by
  obtain ⟨a,ad,ka⟩ := hd.2.2 _ kd
  obtain ⟨b,bd,ab⟩ := hd.2.2 _ ad
  obtain ⟨c,cd,bc⟩ := hd.2.2 _ bd
  obtain ⟨v,lv,_⟩ := level_exists_unique Z (hd.1.mem ad)
  obtain ⟨w,lw,_⟩ := level_exists_unique Z (hd.1.mem bd)
  obtain ⟨z,lz,_⟩ := level_exists_unique Z (hd.1.mem cd)
  have kv := (lv.ordinals Z (hd.1.mem kd)).mpr ka
  refine (l.recursion Z _).mpr ⟨c,cd,z,lz,fun p hp => ?_⟩
  obtain ⟨x,hx,y,hp'⟩ := hf.1.1 p hp
  have xv := lv.transitive Z _ (lv.transitive Z _ kv _ ik) _ hx
  have yv := lv.subset_mem Z kv (hq y (hf.2 x y ⟨p,hp,hp'⟩))
  obtain ⟨m,n,e,g,h⟩ := hp'
  exact unordered_inside h lz Z bc lw (unordered_inside e lw Z ab lv xv xv)
    (unordered_inside g lw Z ab lv xv yv)

end Replay.Refutation.Hilbert.W
