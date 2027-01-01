module

public import Cardinals.Triples.MatrixReject
public import Cardinals.Triples.MatrixAppend

/-!
# Producing derived rows without new truth tables

Following the idea of Boyang Hu's LTF/TOP3/MatrixProduce.lean, a
construction may start with an arbitrary longer list of instructions.
This lets independent operands share one growing list. Leaves can be
loaded at initialization. Every subsequent emitted instruction is
required to have nonzero opcode.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 1500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w : V} {t : Valid false (graph w) (unit w) (carrier w)} {b : Labels (carrier w)}
    {L K : Slots t b} {r i j S U a : V}
variable {p q u d tag x y k : V} {A C : RankTest L r}


/-- This particular row remains available under every extension. -/
structure Stored (p i : V) {w : V} {t : Valid false (graph w) (unit w) (carrier w)}
    {b : Labels (carrier w)} {L : Slots t b} {r : V} (A : RankTest L r) : Prop where
  inside : i < len p
  frame : Frame L (env p i)
  reads : Reads p i A

theorem Stored.keep (s : Stored p i A) (h : Extends p q) : Stored q i A :=
  ⟨s.inside.trans_le h.le,by
    unfold env
    rw [← h.rows i s.inside]
    exact s.frame,fun _ _ c ha =>
    (h.test_iff s.inside).symm.trans (s.reads c ha)⟩

structure Added (p q : V) : Prop extends Extends p q where
  derived : ∀ j, len p ≤ j → j < len q → op q j ≠ 0

theorem Added.refl (p : V) : Added p p :=
  ⟨⟨rfl,le_rfl,fun _ _ => rfl⟩,fun _ le lt => (lt.not_ge le).elim⟩

theorem Added.trans (h : Added p q) (k : Added q u) : Added p u := by
  refine ⟨h.toExtends.trans k.toExtends,fun j hj ju => ?_⟩
  rcases lt_or_ge j (len q) with lt | le
  · unfold op
    rw [← k.rows j lt]
    exact h.derived j hj lt
  exact k.derived j le ju

structure Written (q i r d tag x y : V) : Prop where
  inside : i < len q
  depth : dep q i = r
  frame : env q i = d
  opcode : op q i = tag
  first : src q i = x
  second : arg q i = y

theorem write (p r d tag x y : V) :
    ∃ q, Extends p q ∧ len q = len p + 1 ∧ Written q (len p) r d tag x y := by
  obtain ⟨q,h,len',eq⟩ := append p ⟪r,d,tag,x,y⟫
  refine ⟨q,h,len',⟨by rw [len']; exact lt_add_one _,?_,?_,?_,?_,?_⟩⟩ <;>
    simp only [dep,env,op,src,arg,eq,pi₁_pair,pi₂_pair]

theorem emit (p r d x y : V) (nonzero : tag ≠ 0) :
    ∃ q, Added p q ∧ Written q (len p) r d tag x y := by
  obtain ⟨q,h,len',eq⟩ := write p r d tag x y
  refine ⟨q,⟨h,?_⟩,eq⟩
  intro j le lt
  rw [len'] at lt
  rw [(le.antisymm (lt_succ_iff_le.mp lt)).symm,eq.opcode]
  exact nonzero

theorem Written.line {t : Valid false (graph (world q)) (unit (world q)) (carrier (world q))}
    {b : Labels (carrier (world q))} {L : Slots t b}
    (h : Written q i r d tag x y) (fr : Frame L d) : Line q i L r tag :=
  ⟨h.inside,h.depth,by rwa [h.frame],h.opcode⟩

/-- Loading an actual test is separate from computing with previously
loaded tests. In particular, no derived operation invokes this lemma. -/
theorem load_leaf (A : RankTest L r) (hp : world p = w)
    (hb : b.val = base w) (l : Bounded L) :
    ∃ q, Extends p q ∧ Stored q (len p) A := by
  obtain ⟨d,fr⟩ := l.frame hb
  have data : ∃ z : V, ∀ S a, Clean w r S → Column t r S → L.valid (point t S 0) a →
      (⟪S,a⟫ ∈ z ↔ A.holds S a) := by
    subst w
    exact pack_leaf A fr
  obtain ⟨z,hz⟩ := data
  obtain ⟨q,h,_,made⟩ := write p r d 0 z 0
  have hq := h.same.symm.trans hp
  clear hp
  subst w
  refine ⟨q,h,made.inside,(made.line fr).frame,(made.line fr).leaf ?_⟩
  rw [made.first]
  exact hz

structure Produce (p : V) {w : V} {t : Valid false (graph w) (unit w) (carrier w)}
    {b : Labels (carrier w)} {L : Slots t b} {r : V} (A : RankTest L r) : Prop where
  trial : world p = w
  base_eq : b.val = base w
  bounded : Bounded L
  run : ∀ q, Extends p q → ∃ u i, Added q u ∧ Stored u i A

theorem Stored.produce (s : Stored p i A) (hp : world p = w)
    (hb : b.val = base w) (l : Bounded L) : Produce p A :=
  ⟨hp,hb,l,fun q h => ⟨q,i,Added.refl _,s.keep h⟩⟩

namespace Produce

theorem output (h : Produce p A) : ∃ q i, Added p q ∧ Stored q i A :=
  h.run p (Added.refl _).toExtends

theorem both_outputs (h : Produce p A) {s : V} {D : RankTest K s} (g : Produce p D) :
    ∃ q i j, Added p q ∧ Stored q i A ∧ Stored q j D := by
  obtain ⟨u,i,pu,first⟩ := h.output
  obtain ⟨v,j,uv,second⟩ := g.run u pu.toExtends
  exact ⟨v,i,j,pu.trans uv,first.keep uv.toExtends,second⟩

theorem reject (h : Produce p A) : Produce p A.K := by
  refine ⟨h.trial,h.base_eq,h.bounded,fun q pq => ?_⟩
  obtain ⟨u,j,qu,first⟩ := h.run q pq
  obtain ⟨d,fr⟩ := h.bounded.frame h.base_eq
  obtain ⟨v,uv,made⟩ := emit u (r+1) d j 0 (tag := 3) (by norm_num)
  have eq := (pq.trans (qu.trans uv).toExtends).same.symm.trans h.trial
  subst w
  refine ⟨v,len u,qu.trans uv,made.inside,(made.line fr).frame,(made.line fr).reject h.base_eq ?_ ?_⟩
  · rw [made.first]; exact first.inside
  rw [made.first]
  exact (first.keep uv.toExtends).reads

theorem raise (h : Produce p A) (ri : r ≤ i) : Produce p (A.raise ri) := by
  refine ⟨h.trial,h.base_eq,h.bounded,fun q pq => ?_⟩
  obtain ⟨u,j,qu,first⟩ := h.run q pq
  obtain ⟨d,fr⟩ := h.bounded.frame h.base_eq
  obtain ⟨v,uv,made⟩ := emit u i d j 0 (tag := 1) (by norm_num)
  have eq := (pq.trans (qu.trans uv).toExtends).same.symm.trans h.trial
  subst w
  refine ⟨v,len u,qu.trans uv,made.inside,(made.line fr).frame,(made.line fr).copy ri ?_ ?_⟩
  · rw [made.first]; exact first.inside
  rw [made.first]
  exact (first.keep uv.toExtends).reads

theorem meet (h : Produce p A) (g : Produce p C) : Produce p (A.both C) := by
  refine ⟨h.trial,h.base_eq,h.bounded,fun q pq => ?_⟩
  obtain ⟨u,j,qu,first⟩ := h.run q pq
  obtain ⟨v,k,uv,second⟩ := g.run u (pq.trans qu.toExtends)
  obtain ⟨d,fr⟩ := h.bounded.frame h.base_eq
  obtain ⟨z,vz,made⟩ := emit v r d j k (tag := 2) (by norm_num)
  have eq := (pq.trans ((qu.trans uv).trans vz).toExtends).same.symm.trans h.trial
  subst w
  refine ⟨z,len v,(qu.trans uv).trans vz,made.inside,(made.line fr).frame,(made.line fr).meet ?_ ?_ ?_ ?_⟩
  · rw [made.first]; exact first.inside.trans_le uv.le
  · rw [made.second]; exact second.inside
  · rw [made.first]; exact (first.keep (uv.trans vz).toExtends).reads
  rw [made.second]
  exact (second.keep vz.toExtends).reads

theorem project {D : RankTest (L.prod K) r} (h : Produce p D)
    (l : Bounded L) (k : Bounded K) : Produce p (OnePair.someArg D) := by
  refine ⟨h.trial,h.base_eq,l,fun q pq => ?_⟩
  obtain ⟨u,j,qu,first⟩ := h.run q pq
  obtain ⟨d,fr⟩ := l.frame h.base_eq
  obtain ⟨e,ek⟩ := k.frame h.base_eq
  obtain ⟨v,uv,made⟩ := emit u r d j e (tag := 4) (by norm_num)
  have eq := (pq.trans (qu.trans uv).toExtends).same.symm.trans h.trial
  subst w
  refine ⟨v,len u,qu.trans uv,made.inside,(made.line fr).frame,(made.line fr).project ?_ ?_ ?_⟩
  · rw [made.second]; exact ek
  · rw [made.first]; exact first.inside
  rw [made.first]
  exact (first.keep uv.toExtends).reads

end Produce

end Cardinals.Triples.Code.Internal.MatrixPA
end
