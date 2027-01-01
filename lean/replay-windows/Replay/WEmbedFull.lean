module
public import Replay.WEmbedModel

@[expose] public section

/-! In a full ambient setting the cylindric test is also necessary.
Choose the relation of pairs of sets of assignments defined on both
sides by the same ordinary formula. Fullness here is an external
hypothesis for this converse. It is not part of the sentence and is
not assumed in the preservation theorem for arbitrary models. -/

set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W
variable {D : Type} {R : D → D → Prop} {j a b o r : D}

namespace Cyl

def Pure (R : D → D → Prop) (o a p : D) := ∀ s, R s p → FunTo R s o a

def AllPredicates (R : D → D → Prop) (o a : D) :=
  ∀ P : D → Prop, ∃ p, Pure R o a p ∧ ∀ s, FunTo R s o a → (R s p ↔ P s)

structure Full (R : D → D → Prop) (o a b : D) : Prop where
  left : AllPredicates R o a
  right : AllPredicates R o b
  relations : ∀ S : D → D → Prop, ∃ r, ∀ p q,
    App R r p q ↔ Pure R o a p ∧ Pure R o b q ∧ S p q

variable {c : ℕ → Points R o}

private theorem falseExists (h : AllPredicates R o a) :
    ∃ p, Pure R o a p ∧ Never R o a p ∧ Tests c a .bot p := by
  obtain ⟨p,hp,pf⟩ := h (fun _ => False)
  exact ⟨p,hp,fun s hs => (pf s hs).mp,fun s hs _ _ => pf s hs⟩

private theorem eqExists (h : AllPredicates R o a) (i k : ℕ) :
    ∃ p, Pure R o a p ∧ SameAt R o a p (c i).val (c k).val ∧ Tests c a (.eq i k) p := by
  obtain ⟨p,hp,pf⟩ := h (fun s => ∃ x, App R s (c i).val x ∧ App R s (c k).val x)
  have same : SameAt R o a p (c i).val (c k).val := by
    intro s hs x hx y hy
    rw [pf s hs]
    constructor
    · rintro ⟨z,hz,hz'⟩
      exact (hs.1.unique hx hz).trans (hs.1.unique hz' hy)
    rintro rfl
    exact ⟨x,hx,hy⟩
  refine ⟨p,hp,same,fun s hs _ hh => ?_⟩
  exact (same s hs _ (hh i (Nat.lt_succ_of_le (le_max_left _ _)))
    _ (hh k (Nat.lt_succ_of_le (le_max_right _ _)))).trans Subtype.val_inj

private theorem memExists (h : AllPredicates R o a) (i k : ℕ) :
    ∃ p, Pure R o a p ∧ MemberAt R o a p (c i).val (c k).val ∧ Tests c a (.mem i k) p := by
  obtain ⟨p,hp,pf⟩ := h (fun s => ∃ x y, App R s (c i).val x ∧ App R s (c k).val y ∧ R x y)
  have member : MemberAt R o a p (c i).val (c k).val := by
    intro s hs x hx y hy
    rw [pf s hs]
    constructor
    · rintro ⟨u,v,hu,hv,r⟩
      rwa [hs.1.unique hx hu,hs.1.unique hy hv]
    exact fun r => ⟨x,y,hx,hy,r⟩
  refine ⟨p,hp,member,fun s hs _ hh => ?_⟩
  exact member s hs _ (hh i (Nat.lt_succ_of_le (le_max_left _ _)))
    _ (hh k (Nat.lt_succ_of_le (le_max_right _ _)))

private theorem allExists (h : AllPredicates R o a) (p i : D) :
    ∃ u, Pure R o a u ∧ Quantify R o a p i u :=
  h (fun s => ∀ t, FunTo R t o a → Away R o s t i → R t p)

private theorem impExists (h : AllPredicates R o a) (p u : D) :
    ∃ w, Pure R o a w ∧ Implies R o a p u w :=
  h (fun s => R s p → R s u)

private theorem test_agrees (hj : FunTo R j a b)
    (el : ∀ f : Form, ∀ σ : ℕ → Points R a,
      f.eval (induced R a) σ ↔ f.eval (induced R b) (hj.atPoint ∘ σ))
    {s t p q : D} {f : Form} (hp : Tests c a f p) (hq : Tests c b f q)
    (hs : FunTo R s o a) (ht : FunTo R t o b) (hm : Mapped R j o s t) :
    R s p ↔ R t q := by
  let σ := hs.atPoint ∘ c
  have hx : Hits c s σ (span f) := fun _ _ => hs.atPoint_app _
  have hy : Hits c t (hj.atPoint ∘ σ) (span f) :=
    fun i _ => hm _ (c i).property _ (hs.atPoint_app _) _ (hj.atPoint_app _)
  exact (hp s hs _ hx).trans ((el f σ).trans (hq t ht _ hy).symm)

theorem Full.closed_exists (h : Full R o a b) (hc : Function.Bijective c)
    (ha : Patches R o a) (hb : Patches R o b) (hj : FunTo R j a b)
    (el : ∀ f : Form, ∀ σ : ℕ → Points R a,
      f.eval (induced R a) σ ↔ f.eval (induced R b) (hj.atPoint ∘ σ)) :
    ∃ r, Closed R j o a b r := by
  obtain ⟨r,hr⟩ := h.relations (fun p q => ∃ f, Tests c a f p ∧ Tests c b f q)
  have index (x : D) (hx : R x o) : ∃ i, (c i).val = x := by
    obtain ⟨i,hi⟩ := hc.2 ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  refine ⟨r,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨p,hp,f,v⟩ := falseExists (c := c) h.left
    obtain ⟨q,hq,g,w⟩ := falseExists (c := c) h.right
    exact ⟨p,q,(hr _ _).mpr ⟨hp,hq,.bot,v,w⟩,f,g⟩
  · intro x hx y hy
    obtain ⟨i,rfl⟩ := index _ hx
    obtain ⟨k,rfl⟩ := index _ hy
    obtain ⟨p,hp,f,v⟩ := eqExists (c := c) h.left i k
    obtain ⟨q,hq,g,w⟩ := eqExists (c := c) h.right i k
    exact ⟨p,q,(hr _ _).mpr ⟨hp,hq,.eq i k,v,w⟩,f,g⟩
  · intro x hx y hy
    obtain ⟨i,rfl⟩ := index _ hx
    obtain ⟨k,rfl⟩ := index _ hy
    obtain ⟨p,hp,f,v⟩ := memExists (c := c) h.left i k
    obtain ⟨q,hq,g,w⟩ := memExists (c := c) h.right i k
    exact ⟨p,q,(hr _ _).mpr ⟨hp,hq,.mem i k,v,w⟩,f,g⟩
  · intro p q hpq u v huv
    obtain ⟨_,_,f,hp,hq⟩ := (hr _ _).mp hpq
    obtain ⟨_,_,g,hu,hv⟩ := (hr _ _).mp huv
    obtain ⟨w,hw,iw⟩ := impExists h.left p u
    obtain ⟨z,hz,iz⟩ := impExists h.right q v
    exact ⟨w,z,(hr _ _).mpr ⟨hw,hz,.imp f g,test_imp hp hu iw,test_imp hq hv iz⟩,iw,iz⟩
  · intro p q hpq x hx
    obtain ⟨i,rfl⟩ := index _ hx
    obtain ⟨_,_,f,hp,hq⟩ := (hr _ _).mp hpq
    obtain ⟨u,hu,au⟩ := allExists h.left p (c i).val
    obtain ⟨v,hv,av⟩ := allExists h.right q (c i).val
    exact ⟨u,v,(hr _ _).mpr
      ⟨hu,hv,.all i f,test_all ha hc.1 hp au,test_all hb hc.1 hq av⟩,au,av⟩
  intro p q hpq s hs t ht hm
  obtain ⟨_,_,_,hp,hq⟩ := (hr _ _).mp hpq
  exact test_agrees hj el hp hq hs ht hm

end Cyl

theorem elementary_iff (Z : Sets.Axioms R) (ho : Omega R o)
    {c : ℕ → Points R o} (hc : Function.Bijective c) (full : Cyl.Full R o a b)
    (hj : FunTo R j a b) :
    Elementary R j a b ↔ ∀ f : Form, ∀ σ : ℕ → Points R a,
      f.eval (induced R a) σ ↔ f.eval (induced R b) (hj.atPoint ∘ σ) := by
  refine ⟨fun h => h.preserves_of_axioms Z, fun el => ⟨hj,o,ho,?_⟩⟩
  exact full.closed_exists hc (.of_axioms Z _ _) (.of_axioms Z _ _) hj el

end Replay.Refutation.Hilbert.W
