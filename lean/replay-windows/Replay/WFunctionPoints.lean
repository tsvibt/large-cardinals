module
public import Replay.WMarked

@[expose] public section

/-! Function closure and the value of the moved graph at the critical
point. The function is an arbitrary set of the model, even when its
domain is externally ill founded. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
variable {D : Type} {R : D → D → Prop} {d b l f k x y z a t u v m j : D}

theorem pair_room (Z : Sets.Axioms R) (hd : LimitOrd R d) (xd : R x d) (yd : R y d) :
    ∃ a, R a d ∧ R x a ∧ R y a ∧
      ∀ v, Level R a v → ∀ z, Pair R x y z → R z v := by
  obtain ⟨i,id',xi,yi⟩ := higher_strength hd xd yd
  obtain ⟨h,hd',ih⟩ := hd.2.2 i id'
  obtain ⟨a,ad,ha⟩ := hd.2.2 h hd'
  obtain ⟨s,li,_⟩ := level_exists_unique Z (hd.1.mem id')
  obtain ⟨w,lh,_⟩ := level_exists_unique Z (hd.1.mem hd')
  have sub := (hd.1.mem ad).1
  have ia := sub _ ha _ ih
  exact ⟨a,ad,sub _ ia _ xi,sub _ ia _ yi,fun _ la _ p =>
    pair_level Z li lh la ih ha ((li.ordinals Z (hd.1.mem xd)).mpr xi)
      ((li.ordinals Z (hd.1.mem yd)).mpr yi) p⟩

theorem graph_in_level (Z : Sets.Axioms R) (hd : LimitOrd R d) (ld : Level R d l)
    (hf : FunTo R f d d) : SubsetOf R f l := by
  intro z hz
  obtain ⟨x,xd,y,p⟩ := hf.1.1 z hz
  obtain ⟨a,ad,_,_,room⟩ := pair_room Z hd xd (hf.2 x y ⟨z,hz,p⟩)
  obtain ⟨v,la,_⟩ := level_exists_unique Z (ld.1.mem ad)
  exact la.mono Z ld (ld.1.1 _ ad) _ (room v la z p)

namespace Segment
variable {φ : Points R u → Points R m} (S : Segment R f k a t u v m j φ)
include S

theorem literal_app (appXY : App R f x y)
    (room : ∀ z, Pair R x y z → R z v) : App R (φ ⟨f,S.parameter⟩).val x y := by
  obtain ⟨z,hz,p⟩ := appXY
  exact ⟨z,(S.agreement z (room z p)).mp hz,p⟩

theorem closed_value (Z : Sets.Axioms R) (hf : FunTo R f d d) (od : Ordinal R d)
    (kd : R k d) (ad : R a d) (dt : R d t) (xk : R x k) (ya : R y a)
    (h : App R f x y) (room : ∀ z, Pair R x y z → R z v) : R y k := by
  obtain ⟨xu,ex⟩ := S.fixes x xk
  have yd := od.1 a ad y ya
  have yu := (S.source.ordinals Z (od.mem yd)).mpr (S.source.1.1 _ dt _ yd)
  have yv := (S.strength.ordinals Z (od.mem yd)).mpr ya
  let F : Points R u := ⟨f,S.parameter⟩
  let X : Points R u := ⟨x,xu⟩
  let Y : Points R u := ⟨y,yu⟩
  let Y' : Points R m := ⟨y,S.contains _ yv⟩
  let K : Points R u := ⟨k,S.critical⟩
  let σ : ℕ → Points R u := fun n => if n = 0 then F else if n = 1 then X else Y
  have tr := S.elementary (allP (fun z => imp (app 0 1 z) (eqv z 2)) 3) σ
  simp (disch := omega) only [allP_eval,imp_eval,app_eval,eqv_eval,assign_same,assign_lt] at tr
  have one : ∀ z, App (induced R u) F X z → z = Y :=
    fun z hz => Subtype.ext (hf.1.unique ((induced_app (S.source.transitive Z) F X z).mp hz) h)
  have new : App (induced R m) (φ F) (φ X) Y' := by
    apply (induced_app S.target _ _ _).mpr
    have e : (φ X).val = x := ex
    rw [e]
    exact S.literal_app h room
  have fixed : Y' = φ Y := tr.mp one _ new
  have ey : (φ Y).val = y := congrArg Subtype.val fixed.symm
  have small : R y (φ K).val := S.image_ordinal.1 _ S.above _ ya
  rcases (od.2 _ yd).2 _ kd with yk|eq|ky
  · exact yk
  · have same : Y = K := Subtype.ext eq
    rw [same] at ey
    rw [ey] at small
    exact (mem_irrefl Z _ small).elim
  have big := (S.maps_mem K Y).mp ky
  rw [ey] at big
  exact (mem_irrefl Z _ (S.image_ordinal.1 _ small _ big)).elim

end Segment

/-- The segment analogue of the function test for Woodinness. It
also gives a lower bound, a measurable critical point, the *exact*
value at k, and a choice of arbitrarily high source level. -/
theorem Woodin.function_points (wd : Woodin R d) (Z : Sets.Axioms R)
    (hf : FunTo R f d d) (bd : R b d) :
    ∃ k, R b k ∧ R k d ∧ Measurable R k ∧
      (∀ x, R x k → ∀ y, App R f x y → R y k) ∧
      ∀ y, App R f k y → ∀ t, Ordinal R t → R d t →
        ∃ a u v m j, ∃ φ : Points R u → Points R m,
          ∃ S : Segment R f k a t u v m j φ, R k a ∧ R y a ∧ R a d ∧
            App R (φ ⟨f,S.parameter⟩).val k y ∧
            ∀ w, Level R y w → SubsetOf R w m := by
  obtain ⟨l,ld,_⟩ := wd.2.2.2
  have lim := wd.2.1
  obtain ⟨k,bk,kd,mk,allSeg⟩ := wd.segments_above Z ld (graph_in_level Z lim ld hf) bd
  refine ⟨k,bk,kd,mk,?_,?_⟩
  · intro x xk y h
    obtain ⟨a,ad,_,ya,room⟩ := pair_room Z lim (ld.1.1 _ kd _ xk) (hf.2 x y h)
    obtain ⟨c,cd,kc,ac⟩ := higher_strength lim kd ad
    obtain ⟨t,st⟩ := successor_exists Z d
    obtain ⟨_,_,_,_,_,P⟩ := allSeg c cd kc t (ordinal_succ ld.1 st) st.self
    obtain ⟨w,lw,_⟩ := level_exists_unique Z (ld.1.mem ad)
    exact P.closed_value Z hf ld.1 kd cd st.self xk ((ld.1.mem cd).1 _ ac _ ya) h
      (fun z p => lw.mono Z P.strength (P.strength.1.1 _ ac) _ (room w lw z p))
  intro y hy t ot dt
  obtain ⟨a,ad,ka,ya,room⟩ := pair_room Z lim kd (hf.2 k y hy)
  obtain ⟨u,v,m,j,φ,S⟩ := allSeg a ad ka t ot dt
  exact ⟨a,u,v,m,j,φ,S,ka,ya,ad,S.literal_app hy (room v S.strength),
    fun _ lw z hz => S.contains z (lw.mono Z S.strength (S.strength.1.1 _ ya) z hz)⟩

end Replay.Refutation.Hilbert.W
