module
public import Replay.WWoodin
public import Replay.WEmbedCases

@[expose] public section

/-! Consequences of the rank-segment sentence in any model of the
checked set axioms. The maps constructed here are genuine functions
on the external domains of the two segments. They preserve every
standard formula. All height comparisons use internal membership. -/

set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W

variable {D : Type} {R : D → D → Prop} {j u v m k d a A l t o : D}

theorem induced_limit (ta : TransitiveSet R a) (p : Points R a) :
    LimitOrd (induced R a) p ↔ LimitOrd R p.val := by
  constructor
  · rintro ⟨h,hn,hs⟩
    refine ⟨(induced_ordinal ta p).mp h,fun e => hn (fun z => e z.val),fun z hz => ?_⟩
    obtain ⟨x,hx,hzx⟩ := hs ⟨z,ta _ p.property _ hz⟩ hz
    exact ⟨x.val,hx,hzx⟩
  rintro ⟨h,hn,hs⟩
  refine ⟨(induced_ordinal ta p).mpr h,?_,fun z hz => ?_⟩
  · exact fun e => hn (fun z hz => e ⟨z,ta _ p.property _ hz⟩ hz)
  obtain ⟨x,hx,hzx⟩ := hs _ hz
  exact ⟨⟨x,ta _ p.property _ hx⟩,hx,hzx⟩

namespace Reaches

variable (r : Reaches R j k a) (h : Elementary R j u m) (Z : Sets.Axioms R)
    (tu : TransitiveSet R u) (tm : TransitiveSet R m) (ok : Ordinal R k) (ka : R k a)

include r h Z tu tm ok ka

theorem image :
    ∃ y, App R j k y ∧ Ordinal R y ∧ R a y ∧ R k y ∧ k ≠ y := by
  obtain ⟨y,hy,hya⟩ := r.2
  have oy := (h.ordinal_iff Z tu tm hy).mp ok
  have ky := oy.1 _ hya _ ka
  exact ⟨y,hy,oy,hya,ky,fun e => mem_irrefl Z k (e.symm ▸ ky)⟩

/-- Reflect the witness k in j(k) to find a member of k, and then
reflect it above any fixed parameter i in k. -/
theorem is_limit : LimitOrd R k := by
  obtain ⟨y,hy,_,_,ky,_⟩ := r.image h Z tu tm ok ka
  let p : Points R u := ⟨k,h.1.1.dom hy⟩
  let q : Points R m := ⟨k,tm _ (h.1.2 _ _ hy) _ ky⟩
  have e : (h.1.atPoint p).val = y := h.1.1.unique (h.1.atPoint_app p) hy
  have eq : induced R m q (h.1.atPoint p) := by
    change R k (h.1.atPoint p).val
    rwa [e]
  refine ⟨ok,?_,?_⟩
  · intro he
    have hp := h.preserves_of_axioms Z (exP (fun i => mem i 0) 1) (fun _ => p)
    simp (disch := omega) only [exP_eval,mem_eval,assign_same,assign_lt] at hp
    obtain ⟨z,hz⟩ := hp.mpr ⟨q,eq⟩
    exact he z.val hz
  intro i hi
  let b : Points R u := ⟨i,h.1.1.dom (r.1 i hi)⟩
  let σ : ℕ → Points R u := fun n => if n = 0 then p else b
  have eb : (h.1.atPoint b).val = i := h.1.1.unique (h.1.atPoint_app b) (r.1 _ hi)
  have rb : induced R m (h.1.atPoint b) q := by
    change R (h.1.atPoint b).val k
    rwa [eb]
  have hp := h.preserves_of_axioms Z (exP (fun z => conj (mem z 0) (mem 1 z)) 2) σ
  simp (disch := omega) only [exP_eval,conj_eval,mem_eval,assign_same,assign_lt] at hp
  obtain ⟨z,hz,hiz⟩ := hp.mpr ⟨q,eq,rb⟩
  exact ⟨z.val,hz,hiz⟩

/-- The critical point is above the ambient omega when both lie in d.
The proof does not assume that the external order is well founded. -/
theorem above_omega (od : Ordinal R d) (kd : R k d) (od' : R o d)
    (ho : Omega R o) : R o k := by
  have hk := r.is_limit h Z tu tm ok ka
  rcases (od.2 _ od').2 _ kd with lt|eq|gt
  · exact lt
  · subst o
    obtain ⟨y,hy,_,_,ky,_⟩ := r.image h Z tu tm ok ka
    let p : Points R u := ⟨k,h.1.1.dom hy⟩
    let q : Points R m := ⟨k,tm _ (h.1.2 _ _ hy) _ ky⟩
    have e : (h.1.atPoint p).val = y := h.1.1.unique (h.1.atPoint_app p) hy
    have eq : induced R m q (h.1.atPoint p) := by
      change R k (h.1.atPoint p).val
      rwa [e]
    have hp := h.preserves_of_axioms Z (exP (fun i => conj (mem i 0) (limit i)) 1)
      (fun _ => p)
    simp (disch := omega) only [exP_eval,conj_eval,mem_eval,limit_eval,assign_same,assign_lt] at hp
    obtain ⟨z,hz,hlim⟩ := hp.mpr ⟨q,eq,(induced_limit tm q).mpr hk⟩
    exact (ho.2 z.val hz ((induced_limit tu z).mp hlim)).elim
  exact (ho.2 k gt hk).elim

end Reaches

/-- What a witness gives on external points. The same map works for all
formulas and all assignments. The graph j resides in the ambient model. -/
structure Segment (R : D → D → Prop) (A k a t u v m j : D)
    (φ : Points R u → Points R m) : Prop where
  source : Level R t u
  strength : Level R a v
  target : TransitiveSet R m
  contains : SubsetOf R v m
  graph : FunTo R j u m
  represents : ∀ x, App R j x.val (φ x).val
  injective : Function.Injective φ
  elementary : ∀ f : Form, ∀ σ, f.eval (induced R u) σ ↔ f.eval (induced R m) (φ ∘ σ)
  fixes : ∀ i, R i k → ∃ hi : R i u, (φ ⟨i,hi⟩).val = i
  critical : R k u
  image_ordinal : Ordinal R (φ ⟨k,critical⟩).val
  moves : R k (φ ⟨k,critical⟩).val ∧ k ≠ (φ ⟨k,critical⟩).val
  above : R a (φ ⟨k,critical⟩).val
  parameter : R A u
  agreement : ∀ x, R x v → (R x A ↔ R x (φ ⟨A,parameter⟩).val)

def HasSegment (R : D → D → Prop) (A k a t : D) :=
  ∃ u v m j, ∃ φ : Points R u → Points R m, Segment R A k a t u v m j φ

theorem Witness.segment (h : Witness R u v a k A) (Z : Sets.Axioms R)
    (ht : Level R t u) (ha : Level R a v) (ok : Ordinal R k) (ka : R k a) :
    HasSegment R A k a t := by
  obtain ⟨m,j,tm,e,r,sub,B,hB,agree⟩ := h
  obtain ⟨y,hy,oy,ay,ky,ne⟩ := r.image e Z (ht.transitive Z) tm ok ka
  have atImage {x z : D} (hx : App R j x z) :
      (e.1.atPoint ⟨x,e.1.1.dom hx⟩).val = z :=
    e.1.1.unique (e.1.atPoint_app _) hx
  refine ⟨u,v,m,j,e.1.atPoint,ht,ha,tm,sub,e.1,e.1.atPoint_app,?_,
    e.preserves_of_axioms Z,fun i hi => ⟨_,atImage (r.1 i hi)⟩,e.1.1.dom hy,
    ?_,?_,?_,e.1.1.dom hB,?_⟩
  · intro x z he
    exact Subtype.ext ((e.eq_iff Z (e.1.atPoint_app x) (e.1.atPoint_app z)).mpr
      (congrArg Subtype.val he))
  · rwa [atImage hy]
  · rw [atImage hy]
    exact ⟨ky,ne⟩
  · rwa [atImage hy]
  · rwa [atImage hB]

theorem ordinal_succ (od : Ordinal R d) (hd : Successor R d t) :
    Ordinal R t := by
  refine ⟨hd.transitive od.1,fun x hx => ⟨?_,fun y hy => ?_⟩⟩
  · rcases (hd _).mp hx with h|rfl
    · exact (od.2 _ h).1
    exact od.1
  rcases (hd _).mp hx with h|rfl <;> rcases (hd _).mp hy with g|rfl
  · exact (od.2 _ h).2 _ g
  · exact .inl h
  · exact .inr (.inr g)
  · exact .inr (.inl rfl)

theorem higher_strength (hd : LimitOrd R d) (kd : R k d) {z : D} (zd : R z d) :
    ∃ a, R a d ∧ R k a ∧ R z a := by
  rcases (hd.1.2 _ kd).2 _ zd with h|rfl|h
  · obtain ⟨a,ha,za⟩ := hd.2.2 _ zd
    exact ⟨a,ha,(hd.1.2 _ ha).1 _ za _ h,za⟩
  · obtain ⟨a,ha,ka⟩ := hd.2.2 _ kd
    exact ⟨a,ha,ka,ka⟩
  obtain ⟨a,ha,ka⟩ := hd.2.2 _ kd
  exact ⟨a,ha,ka,(hd.1.2 _ ha).1 _ ka _ h⟩

/-- A single critical point above omega for each A. It works for every
allowed strength and every domain height. The second clause exhibits
cofinally many strengths with an actual domain, ruling out vacuity. -/
theorem Woodin.segments (w : Woodin R d) (Z : Sets.Axioms R)
    (levelD : Level R d l) (parameter : SubsetOf R A l) :
    ∃ k, R k d ∧ Card R k ∧ LimitOrd R k ∧ (∀ o, Omega R o → R o d → R o k) ∧
      (∀ a, R a d → R k a → ∀ t, Ordinal R t → R d t → HasSegment R A k a t) ∧
      (∀ z, R z d → ∃ a t, R a d ∧ R k a ∧ R z a ∧ Successor R d t ∧
        HasSegment R A k a t) := by
  obtain ⟨_,ld,_,l',hl',choose⟩ := w
  have e := levelD.unique Z hl'
  subst l'
  obtain ⟨k,kd,hk,strong⟩ := choose A parameter
  obtain ⟨t,sd⟩ := successor_exists Z d
  have ot := ordinal_succ ld.1 sd
  obtain ⟨a,ad,ka⟩ := ld.2.2 _ kd
  obtain ⟨u,v,ht,_,m,j,tm,el,r,_⟩ := strong a ad ka t ot sd.self
  have allSeg (x : D) (xd : R x d) (kx : R k x) (s : D) (os : Ordinal R s) (ds : R d s) :
      HasSegment R A k x s := by
    obtain ⟨_,_,hs,hx,hw⟩ := strong x xd kx s os ds
    exact hw.segment Z hs hx hk.1 kx
  refine ⟨k,kd,hk,r.is_limit el Z (ht.transitive Z) tm hk.1 ka,
    fun o ho od => r.above_omega el Z (ht.transitive Z) tm hk.1 ka ld.1 kd od ho,
    allSeg,fun z zd => ?_⟩
  obtain ⟨x,xd,kx,zx⟩ := higher_strength ld kd zd
  exact ⟨x,t,xd,kx,zx,sd,allSeg x xd kx t ot sd.self⟩

/-- A direct consequence for a model of the actual nonlogical axioms.
Both the domain level and the parameters of its critical points are
obtained inside the ambient model. -/
theorem models_segments [Nonempty D] (h : Models R (Sets.nonlogical [sentence])) :
    ∃ d l o, Card R d ∧ Level R d l ∧ Omega R o ∧ R o d ∧
      ∀ A, SubsetOf R A l → ∃ k, R k d ∧ R o k ∧ Card R k ∧ LimitOrd R k ∧
        ∀ z, R z d → ∃ a t, R a d ∧ R k a ∧ R z a ∧ Successor R d t ∧
          HasSegment R A k a t := by
  obtain ⟨Z,d,w⟩ := (models_iff R).mp h
  obtain ⟨o,ho,od⟩ := w.2.2.1
  obtain ⟨l,hl,_⟩ := w.2.2.2
  refine ⟨d,l,o,w.1,hl,ho,od,fun A hA => ?_⟩
  obtain ⟨k,kd,hk,lk,ok,_,segments⟩ := w.segments Z hl hA
  exact ⟨k,kd,ok _ ho od,hk,lk,segments⟩

end Replay.Refutation.Hilbert.W
