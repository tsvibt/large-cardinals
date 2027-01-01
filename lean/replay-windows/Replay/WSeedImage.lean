module
public import Replay.FullMeasure
public import Replay.WMarked

@[expose] public section

/-! Measures derived from arbitrary points of images of sets, with
the projection equation for maps between supports. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
open Filter Hom
variable {D : Type} {R : D → D → Prop} {d l A k a t u v m j i b g X₀ : D}

/-- A family of subsets of any X₀ in V_d indexed below d is itself
in V_d. This bound includes the entire graph of the family. -/
theorem family_bound (Z : Sets.Axioms R) (lim : LimitOrd R d) (ld : Level R d l)
    (id' : R i d) (xl : R X₀ l) (fg : FunTo R g i b)
    (small : ∀ y, R y b → SubsetOf R y X₀) : R g l := by
  obtain ⟨h,hd,p,lh,xp⟩ := (ld.limit Z lim X₀).mp xl
  obtain ⟨e,ed,ie,he⟩ := higher_strength lim id' hd
  obtain ⟨n,nd,en⟩ := lim.2.2 _ ed
  obtain ⟨c,cd,nc⟩ := lim.2.2 _ nd
  obtain ⟨s,ls,_⟩ := level_exists_unique Z (ld.1.mem ed)
  obtain ⟨w,lw,_⟩ := level_exists_unique Z (ld.1.mem nd)
  obtain ⟨z,lz,_⟩ := level_exists_unique Z (ld.1.mem cd)
  have is' := (ls.ordinals Z (ld.1.mem id')).mpr ie
  have xs := lh.mono Z ls (ls.1.1 _ he) _ xp
  refine (ld.recursion Z g).mpr ⟨c,cd,z,lz,?_⟩
  intro q hq
  obtain ⟨x,hx,y,h⟩ := fg.1.1 q hq
  exact pair_level Z ls lw lz en nc (ls.transitive Z _ is' _ hx)
    (ls.subset_mem Z xs (small y (fg.2 x y ⟨q,hq,h⟩))) h

namespace SeedImage

variable {φ : Points R u → Points R m}

/-- Restrict an external predicate to the domain of a seed. -/
def Cut (X : Points R u) (E : D → Prop) (B : Points R u) :=
  ∀ x, R x B.val ↔ R x X.val ∧ E x

def Large (φ : Points R u → Points R m) (X : Points R u) (p : Points R m) (E : D → Prop) :=
  ∃ B : Points R u, Cut X E B ∧ R p.val (φ B).val

variable (M : FullRank R) (S : Segment R A k a t u v m j φ)
  (X : Points R u) (p : Points R m) (hp : R p.val (φ X).val)

include M S in
theorem cut (E : D → Prop) : ∃ B, Cut X E B := by
  obtain ⟨B,h⟩ := M.full X.val E
  exact ⟨⟨B,S.source.subset_mem M.axioms X.property (fun x hx => ((h x).mp hx).1)⟩,h⟩

theorem read (Z : Sets.Axioms R) {X B : Points R u} {p : Points R m} {E : D → Prop}
    (h : Cut X E B) : Large φ X p E ↔ R p.val (φ B).val := by
  constructor
  · rintro ⟨C,hC,g⟩
    have e : C = B := Subtype.ext (Z.ext _ _ fun x => (hC x).trans (h x).symm)
    rwa [e] at g
  exact fun g => ⟨B,h,g⟩

include M S in
theorem upward (E F : D → Prop) (h : Large φ X p E) (le : ∀ x, E x → F x) :
    Large φ X p F := by
  obtain ⟨B,hB,e⟩ := h
  obtain ⟨C,hC⟩ := cut M S X F
  let σ : ℕ → Points R u := fun n => if n = 0 then B else C
  have tr := S.elementary (allP (fun z => imp (mem z 0) (mem z 1)) 2) σ
  simp (disch := omega) only [allP_eval,imp_eval,mem_eval,assign_same,assign_lt] at tr
  refine ⟨C,hC,tr.mp (fun x hx => ?_) p e⟩
  obtain ⟨hx',he⟩ := (hB x.val).mp hx
  exact (hC _).mpr ⟨hx',le _ he⟩

include M S in
theorem both (E F : D → Prop) (e : Large φ X p E) (f : Large φ X p F) :
    Large φ X p (fun x => E x ∧ F x) := by
  obtain ⟨B,hB,eb⟩ := e
  obtain ⟨C,hC,ec⟩ := f
  obtain ⟨H,hH⟩ := cut M S X (fun x => E x ∧ F x)
  let σ : ℕ → Points R u := fun n => if n = 0 then B else if n = 1 then C else H
  have tr := S.elementary (allP (fun z => imp (mem z 0) (imp (mem z 1) (mem z 2))) 3) σ
  simp (disch := omega) only [allP_eval,imp_eval,mem_eval,assign_same,assign_lt] at tr
  refine ⟨H,hH,tr.mp (fun x xb xc => ?_) p eb ec⟩
  obtain ⟨hx,he⟩ := (hB x.val).mp xb
  exact (hH _).mpr ⟨hx,he,((hC x.val).mp xc).2⟩

include M S hp in
theorem decides (E : D → Prop) : Large φ X p E ∨ Large φ X p (fun x => ¬E x) := by
  obtain ⟨B,hB⟩ := cut M S X E
  obtain ⟨C,hC⟩ := cut M S X (fun x => ¬E x)
  let σ : ℕ → Points R u := fun n => if n = 0 then X else if n = 1 then B else C
  have tr := S.elementary (allP (fun z => imp (mem z 0) (disj (mem z 1) (mem z 2))) 3) σ
  simp (disch := omega) only [allP_eval,imp_eval,disj_eval,mem_eval,assign_same,assign_lt] at tr
  rw [read M.axioms hB,read M.axioms hC]
  exact tr.mp (fun x hx => (Classical.em (E x.val)).imp
    (fun h => (hB _).mpr ⟨hx,h⟩) (fun h => (hC _).mpr ⟨hx,h⟩)) p hp

include S in
theorem proper {E : D → Prop} (e : Large φ X p E) :
    ∃ x, R x X.val ∧ E x := by
  obtain ⟨B,hB,eb⟩ := e
  have tr := S.elementary (exP (fun z => mem z 0) 1) (fun _ => B)
  simp (disch := omega) only [exP_eval,mem_eval,assign_lt,assign_same] at tr
  obtain ⟨x,hx⟩ := tr.mpr ⟨p,eb⟩
  exact ⟨x.val,(hB x.val).mp hx⟩

include M S hp in
theorem derived :
    ∃ μ : Ultrafilter D, ∀ E : D → Prop, (∀ᶠ x in μ.toFilter, E x) ↔ Large φ X p E := by
  classical
  let F : Filter D := {
    sets := {s | Large φ X p (fun x => x ∈ s)}
    univ_sets := ⟨X,fun _ => ⟨fun h => ⟨h,trivial⟩,And.left⟩,hp⟩
    sets_of_superset := by
      intro s t h g
      exact upward M S X p (fun x => x ∈ s) (fun x => x ∈ t) h (fun _ hx => g hx)
    inter_sets := by
      intro s t h g
      exact both M S X p (fun x => x ∈ s) (fun x => x ∈ t) h g
  }
  have alt (s : Set D) : sᶜ ∉ F ↔ s ∈ F := by
    constructor
    · intro h
      exact (decides M S X p hp (fun x => x ∈ s)).resolve_right h
    intro h g
    have bad := both M S X p (fun x => x ∈ s) (fun x => x ∉ s) h g
    obtain ⟨_,_,yes,no⟩ := proper S X p bad
    exact no yes
  exact ⟨Ultrafilter.ofComplNotMemIff F alt,fun _ => Iff.rfl⟩

include S hp in
theorem intersection (Z : Sets.Axioms R) (ok : Ordinal R k)
    (i f x : Points R u) (ik : R i.val k)
    (all : ∀ b, R b i.val → ∃ y : Points R u, App R f.val b y.val ∧ R p.val (φ y).val)
    (cover : ∀ z, R z X.val →
      (∀ b, R b i.val → ∃ y, App R f.val b y ∧ R z y) → R z x.val) :
    R p.val (φ x).val := by
  let σ : ℕ → Points R u := fun n =>
    if n = 0 then X else if n = 1 then i else if n = 2 then f else x
  let test := allP fun z => imp (mem z 0)
    (imp (allP fun b => imp (mem b 1)
      (exP fun y => conj (app 2 b y) (mem z y))) (mem z 3))
  have h := S.elementary (test 4) σ
  simp (disch := omega) only [test,allP_eval,imp_eval,mem_eval,exP_eval,
    conj_eval,app_eval,assign_same,assign_lt] at h
  refine h.mp (fun z hz hh => ?_) p hp ?_
  · apply cover z.val hz
    intro b hb
    let p : Points R u := ⟨b,S.source.transitive Z _ i.property _ hb⟩
    obtain ⟨y,hy,zy⟩ := hh p hb
    exact ⟨y.val,(induced_app (S.source.transitive Z) f p y).mp hy,zy⟩
  intro b hb
  obtain ⟨_,ei⟩ := S.fixes i.val ik
  change R b.val (φ i).val at hb
  have e : (φ i).val = i.val := ei
  rw [e] at hb
  obtain ⟨hu,eb⟩ := S.fixes b.val (ok.1 _ ik _ hb)
  let p : Points R u := ⟨b.val,hu⟩
  have ep : φ p = b := Subtype.ext eb
  obtain ⟨y,hy,ky⟩ := all _ hb
  refine ⟨φ y,?_,ky⟩
  change App (induced R m) (φ f) b (φ y)
  rw [← ep]
  exact (S.maps_app f p y).mp ((induced_app (S.source.transitive Z) f p y).mpr hy)

include M S hp in
theorem complete (hd : LimitOrd R d) (ld : Level R d l) (kd : R k d) (dt : R d t)
    (xl : R X.val l) {μ : Ultrafilter D}
    (hm : ∀ E : D → Prop, (∀ᶠ x in μ.toFilter, E x) ↔ Large φ X p E)
    (ik : R i k) : Intersects (Points R i) μ := by
  intro E h
  let Z := M.axioms
  have sets (r : Points R i) : ∃ B : Points R u, Cut X (E r) B ∧ R p.val (φ B).val :=
    (hm _).mp (h r)
  obtain ⟨G,hG⟩ := Classical.skolem.mp sets
  obtain ⟨W,hW⟩ := Z.power X.val
  obtain ⟨f,hf,atG⟩ := M.graph i W (fun r => (G r).val)
    (fun r => (hW _).mpr (fun z hz => (((hG r).1 z).mp hz).1))
  have fl := family_bound Z hd ld (hd.1.1 _ kd _ ik) xl hf (fun y hy => (hW y).mp hy)
  let F : Points R u := ⟨f,ld.mono Z S.source (S.source.1.1 _ dt) _ fl⟩
  let I : Points R u := ⟨i,S.source.transitive Z _ S.critical i ik⟩
  obtain ⟨B,hB⟩ := cut M S X (fun x => ∀ r, E r x)
  apply (hm _).mpr
  refine ⟨B,hB,intersection S X p hp Z (hd.1.mem kd) I F B ik ?_ ?_⟩
  · intro r hr
    exact ⟨G ⟨r,hr⟩,atG ⟨r,hr⟩,(hG ⟨r,hr⟩).2⟩
  intro z hz all
  apply (hB z).mpr
  refine ⟨hz,fun r => ?_⟩
  obtain ⟨y,hy,zy⟩ := all r.val r.property
  rw [hf.1.unique hy (atG r)] at zy
  exact (((hG r).1 z).mp zy).2

include M S hp in
/-- One external ultrafilter for the seed, simultaneously complete
for every internal length below k, and countably complete. -/
theorem family {o : D} (hd : LimitOrd R d) (ld : Level R d l) (kd : R k d)
    (dt : R d t) (xl : R X.val l) (ho : Omega R o) (ok : R o k) :
    ∃ μ : Ultrafilter D, (∀ E : D → Prop, (∀ᶠ x in μ.toFilter, E x) ↔ Large φ X p E) ∧
      (∀ i, R i k → Intersects (Points R i) μ) ∧ Intersects ℕ μ := by
  obtain ⟨μ,hm⟩ := derived M S X p hp
  have all (i) (hi : R i k) := complete M S X p hp hd ld kd dt xl hm hi
  refine ⟨μ,hm,all,?_⟩
  obtain ⟨f,hf⟩ := ho.injection M.axioms
  intro E h
  let G := fun (i : Points R o) x => ∀ r, f r = i → E r x
  have big (i) : ∀ᶠ x in μ.toFilter, G i x := by
    by_cases e : ∃ r, f r = i
    · obtain ⟨r,rfl⟩ := e
      exact (h r).mono fun x hx l eq => by rw [hf eq]; exact hx
    exact Eventually.of_forall fun _ r eq => (e ⟨r,eq⟩).elim
  exact (all o ok G big).mono fun _ hx r => hx (f r) r rfl

include M S hp in
/-- The measure at the image seed is the pushforward under the
original map. Only the values on the first support matter. -/
theorem project (Y : Points R u) (q : Points R m) (G : Points R u) (f : D → D)
    (res : ∀ x, R x X.val → R (f x) Y.val)
    (graph : ∀ x y, R x X.val → App R G.val x y → y = f x)
    (image : App R (φ G).val p.val q.val) (E : D → Prop) :
    Large φ X p (fun x => E (f x)) ↔ Large φ Y q E := by
  obtain ⟨B,hB⟩ := cut M S X (fun x => E (f x))
  obtain ⟨C,hC⟩ := cut M S Y E
  rw [read M.axioms hB,read M.axioms hC]
  let σ : ℕ → Points R u := fun n =>
    if n = 0 then X else if n = 1 then G else if n = 2 then B else C
  let test := allP fun x => allP fun y => imp (mem x 0)
    (imp (app 1 x y) (iffP (mem x 2) (mem y 3)))
  have tr := S.elementary (test 4) σ
  simp (disch := omega) only [test,allP_eval,imp_eval,app_eval,iffP_eval,mem_eval,
    assign_same,assign_lt] at tr
  refine tr.mp (fun x y hx hy => ?_) p q hp ((induced_app S.target (φ G) p q).mpr image)
  have e := graph x.val y.val hx ((induced_app (S.source.transitive M.axioms) G x y).mp hy)
  change R x.val B.val ↔ R y.val C.val
  rw [hB,hC,e]
  simp only [show R x.val X.val from hx,res _ hx,true_and]

end SeedImage
end Replay.Refutation.Hilbert.W
