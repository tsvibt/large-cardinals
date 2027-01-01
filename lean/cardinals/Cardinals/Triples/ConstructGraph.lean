module

public import Cardinals.Triples.ConstructClass
public import Cardinals.Triples.ConstructIdentity
public import Cardinals.Triples.ConstructFilterHeredity

/-! Compute predicates on a listed set from graphs of the values of
the variables at each input. Graphs need only be correct on the input set. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
set_option maxHeartbeats 2400000
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
  {ops : List Operation} {X B x y : V} {f g : V → V} {p q : V → Prop}

structure Adequate (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (ops : List Operation) : Prop extends ClosedList V ops where
  ident : idOp ∈ ops
  tests : ∀ o ∈ filterOps, o ∈ ops

def Tracks (ops : List Operation) (X : V) (f : V → V) :=
  ∃ r : V, Member ops r ∧ ∀ u ∈ X, ∀ v : V, ⟨u,v⟩ₖ ∈ r ↔ v = f u

def Select (ops : List Operation) (X : V) (p : V → Prop) :=
  ∃ r : V, Member ops r ∧ ∀ u : V, u ∈ r ↔ u ∈ X ∧ p u

namespace Adequate
variable (h : Adequate V ops)
include h

theorem prod (hx : Member ops x) (hy : Member ops y) : Member ops (x ×ˢ y) :=
  operate (h.basic _ prodOp_mem) hx hy ((prodOp_iff ..).mpr rfl)

theorem diff (hx : Member ops x) (hy : Member ops y) : Member ops (x \ y) :=
  operate (h.basic _ diffOp_mem) hx hy ((diffOp_iff ..).mpr rfl)

theorem dom (hx : Member ops x) : Member ops (domain x) :=
  operate (h.basic _ domainOp_mem) hx hx ((domainOp_iff ..).mpr rfl)

theorem swap (hx : Member ops x) : Member ops (swapPair x) :=
  operate (h.perm _ swapPairOp_mem) hx hx ((swapPairOp_iff ..).mpr rfl)

theorem rotate (hx : Member ops x) : Member ops (rotateTriple x) :=
  operate (h.perm _ rotateTripleOp_mem) hx hx ((rotateTripleOp_iff ..).mpr rfl)

theorem identity (hx : Member ops X) : Tracks ops X id :=
  ⟨_,operate h.ident hx hx ((idOp_iff ..).mpr rfl),fun u hu v => by simp [hu,eq_comm]⟩

theorem constant (hx : Member ops X) (hy : Member ops y) : Tracks ops X (fun _ => y) :=
  ⟨_,h.prod hx (two h.toClosedList y y hy hy),fun u hu v => by simp [hu]⟩

theorem first (hx : Member ops X) (hb : Member ops B) :
    Tracks ops (B ×ˢ X) kpair.π₁ := by
  obtain ⟨r,hr,t⟩ := h.identity (h.prod hb hx)
  refine ⟨_,operate (h.tests _ leftOp_mem) hr hr ((leftOp_iff ..).mpr rfl),?_⟩
  intro u hu v
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp hu
  rw [pair_mem_leftGraph]
  simp [t _ (kpair_mem_iff.mpr ⟨ha,hb⟩)]

theorem second (hx : Member ops X) (hb : Member ops B) :
    Tracks ops (B ×ˢ X) kpair.π₂ := by
  obtain ⟨r,hr,t⟩ := h.identity (h.prod hb hx)
  refine ⟨_,operate (h.tests _ rightOp_mem) hr hr ((rightOp_iff ..).mpr rfl),?_⟩
  intro u hu v
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp hu
  rw [pair_mem_rightGraph]
  simp [t _ (kpair_mem_iff.mpr ⟨ha,hb⟩)]

theorem lift (hb : Member ops B) (t : Tracks ops X f) :
    Tracks ops (B ×ˢ X) (fun u => f (kpair.π₂ u)) := by
  obtain ⟨r,hr,t⟩ := t
  refine ⟨_,h.swap (h.rotate (h.prod hb hr)),?_⟩
  intro u hu v
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp hu
  simp only [pair_mem_swapPair,triple_mem_rotateTriple,kpair_mem_iff,t b hb,kpair.π₂_kpair]
  exact and_iff_right ha

theorem cut (hx : Member ops X) (hy : Member ops y)
    (m : ∀ u ∈ X, (u ∈ y ↔ p u)) : Select ops X p := by
  refine ⟨_,h.diff hx (h.diff hx hy),fun u => ?_⟩
  by_cases a : u ∈ X
  · simpa only [mem_sdiff_iff,a,true_and,not_not] using m u a
  simp only [mem_sdiff_iff,a,false_and]

theorem test_eq (hx : Member ops X) (t : Tracks ops X f) (s : Tracks ops X g) :
    Select ops X (fun u => f u = g u) := by
  obtain ⟨r,hr,t⟩ := t
  obtain ⟨s,hs,w⟩ := s
  refine h.cut hx (operate (h.tests _ filterEqOp_mem) hr hs ((filterEqOp_iff ..).mpr rfl)) ?_
  intro u hu
  simp [t u hu,w u hu]

theorem test_mem (hx : Member ops X) (t : Tracks ops X f) (s : Tracks ops X g) :
    Select ops X (fun u => f u ∈ g u) := by
  obtain ⟨r,hr,t⟩ := t
  obtain ⟨s,hs,w⟩ := s
  refine h.cut hx (operate (h.tests _ filterMemOp_mem) hr hs ((filterMemOp_iff ..).mpr rfl)) ?_
  intro u hu
  simp [t u hu,w u hu]

theorem neg (hx : Member ops X) (s : Select ops X p) : Select ops X (fun u => ¬p u) := by
  obtain ⟨r,m,t⟩ := s
  refine h.cut hx (h.diff hx m) ?_
  intro u hu
  rw [mem_sdiff_iff,t]
  simp only [hu,true_and]

theorem conj (hx : Member ops X) (s : Select ops X p) (t : Select ops X q) :
    Select ops X (fun u => p u ∧ q u) := by
  obtain ⟨r,m,v⟩ := s
  obtain ⟨y,l,w⟩ := t
  refine h.cut hx (h.diff m (h.diff m l)) ?_
  intro u hu
  simp only [mem_sdiff_iff,v,w,hu,true_and]
  tauto

theorem disj (hx : Member ops X) (s : Select ops X p) (t : Select ops X q) :
    Select ops X (fun u => p u ∨ q u) := by
  obtain ⟨r,m,v⟩ := h.neg hx (h.conj hx (h.neg hx s) (h.neg hx t))
  refine h.cut hx m ?_
  intro u hu
  rw [v]
  tauto

theorem project (s : Select ops (B ×ˢ X) p) :
    Select ops X (fun u => ∃ v ∈ B, p ⟨v,u⟩ₖ) := by
  obtain ⟨r,m,t⟩ := s
  refine ⟨_,h.dom (h.swap m),fun u => ?_⟩
  simp only [mem_domain_iff,pair_mem_swapPair,t,kpair_mem_iff]
  constructor
  · rintro ⟨v,⟨a,b⟩,e⟩
    exact ⟨b,v,a,e⟩
  rintro ⟨b,v,a,e⟩
  exact ⟨v,⟨a,b⟩,e⟩

end Adequate
end Cardinals.Triples.Construct
end
