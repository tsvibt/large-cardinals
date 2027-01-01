module

public import Cardinals.Triples.BoundedPresent

/-!
# Advancing the numerical cut of a ground trial

A declaration now checks that the current column is available at the
full positive height and has a future of the advertised length. Spending
one edge preserves the entire numerical array and makes every successor
of a present number present. The table and its array of marks stay fixed.
All of these checks are on the proof-side payload.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection
open scoped FFL.FirstOrder.Bounding

namespace Bounded.Store.Guard
open Code Code.Internal IsMapping

/-- At full height, the gap in the first edge already gives the
strict inequality in the availability condition. -/
def Ready (w : M) :=
  0 < π₁ w ∧ GroundCode.edge w (π₁ w) (GroundCode.base w) (GroundCode.current w) ∧
    ∃ W, GroundCode.chain w (π₁ w) (π₁ (π₂ w)) (GroundCode.current w) W

theorem ready_def : ℒₒᵣ-predicate[M] Ready := by
  unfold Ready
  apply Definable.and
  · apply DefinableRel.comp (P := (· < ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := GroundCode.edge)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · apply DefinableFunction₁.comp (F := GroundCode.base); infer_instance
    apply DefinableFunction₁.comp (F := GroundCode.current); infer_instance
  apply Definable.exs
  apply DefinableRel₅.comp (P := GroundCode.chain)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := GroundCode.current); infer_instance
  infer_instance

def live (w i : M) := Ready w ∧ GroundCode.live w i

theorem live_def : ℒₒᵣ-relation[M] live := by
  have := ready_def (M := M)
  have := GroundCode.live_def (M := M)
  unfold live
  apply Definable.and
  · apply DefinablePred.comp (P := Ready); infer_instance
  apply DefinableRel.comp (P := GroundCode.live) <;> infer_instance

def backend (n : M) (t : Tags M) (rest : M → M → Prop)
    (dt : ℒₒᵣ-relation rest) (loc : Local rest) : Backend n where
  tags := t
  live := live
  liveDef := live_def
  frame _ room _ hi := ⟨_,fun i => (and_iff_right hi.1).trans
    (GroundCode.live_iff (GroundCode.valid room) i)⟩
  rest := rest
  restDef := dt
  locality := loc

def pack (H L g e s B U y A : M) := ⟪H,L,g,e,s,B,⟪U,y⟫,A⟫

variable {H L g e s B U y A i n h l w v : M}

theorem live_iff (t : Valid false g e s) :
    live (core (pack H L g e s B U y A)) i ↔
      0 < H ∧ Available t H H B U ∧ (∃ W, Chain t H L U W) ∧
        Present t H B (coord t U 0) i := by
  let b := core (pack H L g e s B U y A)
  have t' : Valid false (GroundCode.graph b) (GroundCode.unit b) (GroundCode.carrier b) := by
    simpa only [b,core,pack,setTail,GroundCode.graph,GroundCode.unit,GroundCode.carrier,
      tail,pi₁_pair,pi₂_pair] using t
  change live b i ↔ _
  simp only [live,Ready,GroundCode.live_iff t',GroundCode.edge_iff t',GroundCode.chain_iff t']
  change (_ ∧ Present t' (π₁ b) (GroundCode.base b)
    (coord t' (GroundCode.current b) 0) i) ↔ _
  simp only [b,core,pack,setTail,GroundCode.graph,GroundCode.unit,
    GroundCode.carrier,GroundCode.base,GroundCode.current,tail,pi₁_pair,pi₂_pair]
  constructor
  · rintro ⟨⟨pos,before,future⟩,p⟩
    exact ⟨pos,⟨le_rfl,before.gap,before⟩,future,p⟩
  rintro ⟨pos,av,future,p⟩
  exact ⟨⟨pos,av.edge,future⟩,p⟩

/-- Only the future length and the current column change. A residual
decoder may use the witnessing edge to transport its own tests. -/
def Advance (w v : M) : Prop :=
  ∃ H L g e s B U V y A, w = pack H (L+1) g e s B U y A ∧
    v = pack H L g e s B V y A ∧ ∃ t : Valid false g e s,
      Edge t H U V ∧ ∃ W, Chain t H L V W

namespace Advance

theorem values (a : Advance w v) (i : M) : value v i = value w i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ := a
  simp only [value,pack,tail,pi₂_pair]

theorem next (a : Advance w v) (hi : live (core w) i) : live (core v) (i+1) := by
  obtain ⟨H,L,g,e,s,B,U,V,y,A,rfl,rfl,t,step,future⟩ := a
  obtain ⟨pos,av,_,p⟩ := (live_iff t).mp hi
  apply (live_iff t).mpr
  refine ⟨pos,av.next step,future,?_⟩
  obtain ⟨j,rfl⟩ := eq_succ_of_pos pos
  exact Present.mono (y := point t U (j+1)) (y' := point t V 0)
    (av.successor p) (t.table.le_of_lt step.gap)

theorem keep (a : Advance w v) (hi : live (core w) i) : live (core v) i := by
  obtain ⟨_,_,_,_,_,_,U,V,_,_,rfl,rfl,t,step,future⟩ := a
  obtain ⟨pos,av,_,p⟩ := (live_iff t).mp hi
  exact (live_iff t).mpr ⟨pos,av.next step,future,Present.mono (y := point t U 0)
    (y' := point t V 0) p (t.table.le_of_lt (step.sep zero_le zero_le))⟩

theorem read_keep (a : Advance w v) (pos : Bool) {p : M} (hp : read pos w p) : read pos v p := by
  obtain ⟨e,⟨lenE,get⟩,ok⟩ := hp
  refine ⟨e,⟨lenE,fun j hj => (get j hj).trans (a.values _).symm⟩,?_⟩
  rwa [a.values,a.values]

theorem dispatch (a : Advance w v) {n : M} {b : Backend n}
    (e : ∀ i, b.live (core w) i → b.live (core v) i)
    (rest : ∀ p, b.rest w p → b.rest v p) (p : M) (hp : b.dispatch w p) :
    b.dispatch v p := by
  unfold Backend.dispatch at hp ⊢
  split
  · rename_i hd
    rw [ite_eq_left hd] at hp
    unfold declare at hp ⊢
    rw [a.values]
    exact e _ hp
  rename_i hd
  rw [ite_eq_right hd] at hp
  split
  · rename_i hs
    rw [ite_eq_left hs] at hp
    exact a.read_keep true hp
  rename_i hs
  rw [ite_eq_right hs] at hp
  split
  · rename_i ht
    rw [ite_eq_left ht] at hp
    exact a.read_keep false hp
  rename_i ht
  rw [ite_eq_right ht] at hp
  exact rest _ hp

end Advance

theorem advance (hr : Ground.Room n h (l+1) w) (hi : live (core w) i) :
    ∃ v, Ground.Room n h l v ∧ Advance w v := by
  obtain ⟨H,L,g,e,s,B,b,hH,lL,d,rfl⟩ := hr
  obtain ⟨L,rfl⟩ := eq_succ_of_pos ((_root_.zero_lt_one.trans_le le_add_self).trans_le lL)
  obtain ⟨U,y,A,rfl⟩ : ∃ U y A, b = ⟪⟪U,y⟫,A⟫ :=
    ⟨π₁ (π₁ b),π₂ (π₁ b),π₂ b,by rw [pair_unpair,pair_unpair]⟩
  obtain ⟨_,_,⟨W,future⟩,_⟩ := (live_iff d.1).mp hi
  obtain ⟨V,step,tail⟩ := future.split
  have size : Ground.marks n H L ≤ Ground.marks n H (L+1) :=
    add_le_add_right (add_le_add_left (add_le_add_left (lt_add_one L).le _) _) _
  exact ⟨pack H L g e s B V y A,
    ⟨H,L,g,e,s,B,_,hH,le_of_add_le_add_right lL,Ground.fewer d size,rfl⟩,
    H,L,g,e,s,B,U,V,y,A,rfl,rfl,d.1,step,W,tail⟩

theorem seed (hr : Ground.Room n (h+1) l w) (A y : M) :
    ∃ v, Ground.Room n h l v ∧ (∀ i, value v i = zget A i) ∧
      ∀ i ≤ n, live (core v) i := by
  obtain ⟨H,L,g,e,s,B,_,hH,lL,_,d,S,x,U,W,av,pair,all⟩ := Ground.seed hr
  obtain ⟨_,_,_,_,_,_,first,into,_,future⟩ := pair
  refine ⟨pack H L g e s B U y A,⟨H,L,g,e,s,B,_,le_self_add.trans hH,lL,d,rfl⟩,
    fun i => ?_,fun i hi => ?_⟩
  · simp only [value,pack,tail,pi₂_pair]
  exact (live_iff d.1).mpr ⟨(_root_.zero_lt_one.trans_le le_add_self).trans_le hH,
    (av.next first).next into,⟨W,future⟩,all i hi⟩

theorem declarations_open (t : Tags M) {rest : M → M → Prop}
    (dt : ℒₒᵣ-relation rest) (loc : Local rest) (f : M↓[ℒₒᵣ] ⊧ F)
    {g : M} (names : ∀ p ∈ g, ∃ i ≤ n, p = ⟪t.decl,i⟫) :
    (backend n t rest dt loc).trials.Open g := by
  let a := backend n t rest dt loc
  have empty := Ground.open_of_f n a.dispatch a.dispatch_def f
  have deq : ℒₒᵣ-relation[M] (fun i y => y = i) := by definability
  obtain ⟨A,hA⟩ := array_choice deq (show ∀ i < n+1, ∃ y, y = i from fun i _ => ⟨i,rfl⟩)
  intro h l
  obtain ⟨w,hw,_⟩ := empty (h+1) l
  obtain ⟨v,hv,ev,alive⟩ := seed hw A 0
  refine ⟨v,hv,fun p hp => ?_⟩
  obtain ⟨j,hj,rfl⟩ := names p hp
  change a.dispatch v ⟪a.tags.decl,j⟫
  simp only [Backend.dispatch,pi₁_pair,ite_true,declare,pi₂_pair,ev,hA j (lt_succ_iff_le.mpr hj)]
  exact alive j hj

end Bounded.Store.Guard

end Cardinals.Triples.Selection
end
