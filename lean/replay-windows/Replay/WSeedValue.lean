module
public import Replay.WSeedImage

@[expose] public section

/-! Evaluate external functions on an internal support by moving
their graphs. Use elementary transfer for strict order and for
composition, with no requirement that the seed is in the range. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W.SeedImage
variable {D : Type} {R : D → D → Prop} {d l A k a t u v m j g : D}
  {φ : Points R u → Points R m}

theorem graph_bound {b c : D} (Z : Sets.Axioms R) (lim : LimitOrd R d)
    (ld : Level R d l) (bl : R b l) (cl : R c l) (fg : FunTo R g b c) : R g l := by
  obtain ⟨i,id',p,li,bp⟩ := (ld.limit Z lim b).mp bl
  obtain ⟨h,hd,q,lh,cq⟩ := (ld.limit Z lim c).mp cl
  obtain ⟨e,ed,ie,he⟩ := higher_strength lim id' hd
  obtain ⟨n,nd,en⟩ := lim.2.2 _ ed
  obtain ⟨r,rd,nr⟩ := lim.2.2 _ nd
  obtain ⟨s,ls,_⟩ := level_exists_unique Z (ld.1.mem ed)
  obtain ⟨w,lw,_⟩ := level_exists_unique Z (ld.1.mem nd)
  obtain ⟨z,lz,_⟩ := level_exists_unique Z (ld.1.mem rd)
  have bs := li.mono Z ls (ls.1.1 _ ie) _ bp
  have cs := lh.mono Z ls (ls.1.1 _ he) _ cq
  refine (ld.recursion Z g).mpr ⟨r,rd,z,lz,?_⟩
  intro o ho
  obtain ⟨x,hx,y,pairXY⟩ := fg.1.1 o ho
  exact pair_level Z ls lw lz en nr (ls.transitive Z _ bs _ hx)
    (ls.transitive Z _ cs _ (fg.2 x y ⟨o,ho,pairXY⟩)) pairXY

def Graph (X G : Points R u) (f : D → D) :=
  ∀ x y, R x X.val → App R G.val x y → y = f x

def Value (φ : Points R u → Points R m) (X : Points R u) (p : Points R m)
    (f : D → D) (z : D) :=
  R z m ∧ ∃ G : Points R u, Graph X G f ∧ App R (φ G).val p.val z

variable (M : FullRank R) (S : Segment R A k a t u v m j φ)
  {X H : Points R u} {p : Points R m} (hp : R p.val (φ X).val)

include M S hp in
theorem value_exists (hd : LimitOrd R d) (ld : Level R d l) (dt : R d t)
    (xl : R X.val l) (hl : R H.val l) (f : D → D) (h : ∀ x, R x X.val → R (f x) H.val) :
    ∃ z, Value φ X p f z ∧ R z (φ H).val := by
  let Z := M.axioms
  obtain ⟨g,hg,atG⟩ := M.graph X.val H.val (fun x => f x.val) (fun x => h _ x.property)
  let G : Points R u := ⟨g,ld.mono Z S.source (S.source.1.1 _ dt) _
    (graph_bound Z hd ld xl hl hg)⟩
  let σ : ℕ → Points R u := fun n => if n = 0 then X else if n = 1 then G else H
  let test := allP fun x => imp (mem x 0) (exP fun y => conj (mem y 2) (app 1 x y))
  have tr := S.elementary (test 3) σ
  simp (disch := omega) only [test,allP_eval,imp_eval,exP_eval,conj_eval,mem_eval,
    app_eval,assign_same,assign_lt] at tr
  have src : ∀ x : Points R u, R x.val X.val →
      ∃ y : Points R u, R y.val H.val ∧ App (induced R u) G x y := by
    intro x hx
    let y : Points R u := ⟨f x.val,S.source.transitive Z _ H.property _ (h _ hx)⟩
    exact ⟨y,h _ hx,(induced_app (S.source.transitive Z) G x y).mpr (atG ⟨x.val,hx⟩)⟩
  obtain ⟨z,hz,appZ⟩ := tr.mp src p hp
  exact ⟨z.val,⟨z.property,G,fun x _ hx e => hg.1.unique e (atG ⟨x,hx⟩),
    (induced_app S.target (φ G) p z).mp appZ⟩,hz⟩

include S in
theorem value_lt (Z : Sets.Axioms R) {f h : D → D} {b c : D}
    (vb : Value φ X p f b) (vc : Value φ X p h c)
    (lt : Large φ X p (fun x => R (f x) (h x))) : R b c := by
  obtain ⟨bm,F,hF,fb⟩ := vb
  obtain ⟨cm,G,hG,gc⟩ := vc
  obtain ⟨B,hB,e⟩ := lt
  let σ : ℕ → Points R u := fun n => if n = 0 then B else if n = 1 then F else G
  let test := allP fun x => allP fun y => allP fun z => imp (mem x 0)
    (imp (app 1 x y) (imp (app 2 x z) (mem y z)))
  have tr := S.elementary (test 3) σ
  simp (disch := omega) only [test,allP_eval,imp_eval,app_eval,mem_eval,assign_same,assign_lt] at tr
  refine tr.mp (fun x y z hx hy hz => ?_) p ⟨b,bm⟩ ⟨c,cm⟩ e
    ((induced_app S.target (φ F) p ⟨b,bm⟩).mpr fb)
    ((induced_app S.target (φ G) p ⟨c,cm⟩).mpr gc)
  obtain ⟨xx,lw⟩ := (hB x.val).mp hx
  change R y.val z.val
  rw [hF _ _ xx ((induced_app (S.source.transitive Z) F x y).mp hy),
    hG _ _ xx ((induced_app (S.source.transitive Z) G x z).mp hz)]
  exact lw

include S hp in
/-- Evaluation commutes with restriction to the older coordinates.
The equality applies to arbitrary choices of representing graphs. -/
theorem composition (Z : Sets.Axioms R) {Y : Points R u} {q : Points R m}
    {f h π : D → D} {b c : D} (proj : Value φ X p π q.val)
    (res : ∀ x, R x X.val → R (π x) Y.val)
    (older : Value φ Y q f b) (newer : Value φ X p h c)
    (same : ∀ x, R x X.val → h x = f (π x)) : c = b := by
  obtain ⟨_,P,hP,pp⟩ := proj
  obtain ⟨bm,F,hF,fb⟩ := older
  obtain ⟨cm,G,hG,gc⟩ := newer
  let σ : ℕ → Points R u := fun n =>
    if n = 0 then X else if n = 1 then P else if n = 2 then F else G
  let test := allP fun x => allP fun y => allP fun z => allP fun w =>
    imp (mem x 0) (imp (app 1 x y) (imp (app 2 y z) (imp (app 3 x w) (eqv w z))))
  have tr := S.elementary (test 4) σ
  simp (disch := omega) only [test,allP_eval,imp_eval,app_eval,mem_eval,eqv_eval,
    assign_same,assign_lt] at tr
  suffices eq : (⟨c,cm⟩ : Points R m) = ⟨b,bm⟩ from congrArg Subtype.val eq
  refine tr.mp (fun x y z w hx hy hz hw => ?_) p q ⟨b,bm⟩ ⟨c,cm⟩ hp
    ((induced_app S.target (φ P) p q).mpr pp)
    ((induced_app S.target (φ F) q ⟨b,bm⟩).mpr fb)
    ((induced_app S.target (φ G) p ⟨c,cm⟩).mpr gc)
  have ey := hP _ _ hx ((induced_app (S.source.transitive Z) P x y).mp hy)
  have yY : R y.val Y.val := ey.symm ▸ res x.val hx
  apply Subtype.ext
  rw [hG _ _ hx ((induced_app (S.source.transitive Z) G x w).mp hw),
    hF _ _ yY ((induced_app (S.source.transitive Z) F y z).mp hz),ey,same _ hx]

end Replay.Refutation.Hilbert.W.SeedImage
