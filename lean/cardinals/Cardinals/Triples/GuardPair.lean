module

public import Cardinals.Triples.Guard

/-!
# Keeping the distinguished pair when the trial advances

The extra payload is ⟪S,x,Y⟫. The first two entries are the old column
and the row making its two copies. The residual tests can still use Y.
The chain beyond the current column is existential. This lets the same
test pass after any advance with enough future at its target.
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
open Code Code.Internal IsMapping GroundCode

def moves (w x S O : M) :=
  ∀ i ≤ π₁ w, entry w O i = op (graph w) x (entry w S i)

theorem moves_def : ℒₒᵣ-relation₄[M] moves := by
  unfold moves
  apply Definable.all
  apply Definable.imp
  · apply DefinableRel.comp (P := (· ≤ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableRel.comp (P := Eq)
  · apply DefinableFunction₃.comp (F := entry) <;> infer_instance
  apply DefinableFunction₃.comp (F := op)
  · apply DefinableFunction₁.comp (F := graph); infer_instance
  · infer_instance
  apply DefinableFunction₃.comp (F := entry) <;> infer_instance

def copies (w S x : M) :=
  0 < π₁ w ∧ edge w (π₁ w) (base w) S ∧
    ∃ W, x ∈ carrier w ∧ ties false (graph w) (unit w) x (entry w S 0) ∧
      ∃ O P, moves w x S O ∧ moves w x O P ∧ edge w (π₁ w) S O ∧
        edge w (π₁ w) O (current w) ∧ edge w (π₁ w) P (current w) ∧
        chain w (π₁ w) (π₁ (π₂ w)) (current w) W

theorem copies_def : ℒₒᵣ-relation₃[M] copies := by
  have := moves_def (M := M)
  unfold copies
  apply Definable.and
  · apply DefinableRel.comp (P := (· < ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := edge)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · apply DefinableFunction₁.comp (F := base); infer_instance
    infer_instance
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel.comp (P := (· ∈ ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := carrier); infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := ties false)
    · apply DefinableFunction₁.comp (F := graph); infer_instance
    · apply DefinableFunction₁.comp (F := unit); infer_instance
    · infer_instance
    apply DefinableFunction₃.comp (F := entry) <;> infer_instance
  apply Definable.exs
  apply Definable.exs
  apply Definable.and
  · apply DefinableRel₄.comp (P := moves) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := moves) <;> infer_instance
  apply Definable.and
  · apply DefinableRel₄.comp (P := edge)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · infer_instance
    infer_instance
  iterate 2
    apply Definable.and
    · apply DefinableRel₄.comp (P := edge)
      · infer_instance
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      · infer_instance
      apply DefinableFunction₁.comp (F := current); infer_instance
  apply DefinableRel₅.comp (P := chain)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := current); infer_instance
  infer_instance

def payload (w : M) := π₂ (π₁ (tail 6 w))

def paired (w : M) := copies w (π₁ (payload w)) (π₁ (π₂ (payload w)))

theorem paired_def : ℒₒᵣ-predicate[M] paired := by
  have := tail_def (M := M) 6
  have : ℒₒᵣ-function₁[M] payload := by unfold payload; definability
  have := copies_def (M := M)
  unfold paired
  apply DefinableRel₃.comp (P := copies)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁)
    apply DefinableFunction₁.comp (F := payload); infer_instance
  apply DefinableFunction₁.comp (F := pi₁)
  apply DefinableFunction₁.comp (F := pi₂)
  apply DefinableFunction₁.comp (F := payload); infer_instance

theorem paired_test_def : ℒₒᵣ-relation[M] (fun w _ => paired (core w)) := by
  have := core_def (M := M)
  have := paired_def (M := M)
  apply DefinablePred.comp (P := paired)
  apply DefinableFunction₁.comp (F := core); infer_instance

theorem paired_local : Local (M := M) (fun w _ => paired (core w)) := by
  intro w v p e _ h
  rwa [← e]

def both (w i : M) := paired w ∧ Guard.live w i

theorem both_def : ℒₒᵣ-relation[M] both := by
  have := paired_def (M := M)
  have := Guard.live_def (M := M)
  unfold both
  apply Definable.and
  · apply DefinablePred.comp (P := paired); infer_instance
  apply DefinableRel.comp (P := Guard.live) <;> infer_instance

def pairedBackend (n : M) (t : Tags M) (rest : M → M → Prop)
    (dt : ℒₒᵣ-relation rest) (loc : Local rest) : Backend n where
  tags := t
  live := both
  liveDef := both_def
  frame w room i hi := by
    obtain ⟨f,hf⟩ := (Guard.backend n t rest dt loc).frame w room i hi.2
    exact ⟨f,fun j => (and_iff_right hi.1).trans (hf j)⟩
  rest := rest
  restDef := dt
  locality := loc

variable {H L g e s B S x U Y A n h l w v : M}

theorem paired_iff (t : Valid false g e s) :
    paired (core (pack H L g e s B U ⟪S,x,Y⟫ A)) ↔
      0 < H ∧ Available t H H B S ∧ ∃ W, Pair t H L S x U W := by
  let b := core (pack H L g e s B U ⟪S,x,Y⟫ A)
  have t' : Valid false (graph b) (unit b) (carrier b) := by
    simpa only [b,core,pack,setTail,GroundCode.graph,GroundCode.unit,carrier,tail,pi₁_pair,pi₂_pair] using t
  change paired b ↔ _
  simp only [paired,copies,moves,edge_iff t',chain_iff t',entry_eq t']
  simp only [payload,b,core,pack,setTail,GroundCode.graph,GroundCode.unit,carrier,base,current,tail,pi₁_pair,pi₂_pair]
  constructor
  · rintro ⟨pos,before,p⟩
    exact ⟨pos,⟨le_rfl,before.gap,before⟩,p⟩
  rintro ⟨pos,av,p⟩
  exact ⟨pos,av.edge,p⟩

theorem Advance.paired_keep (a : Advance w v) (p : paired (core w)) : paired (core v) := by
  obtain ⟨H,L,g,e,s,B,U,V,y,A,rfl,rfl,t,step,W,future⟩ := a
  obtain ⟨S,x,Y,rfl⟩ : ∃ S x Y, y = ⟪S,x,Y⟫ :=
    ⟨π₁ y,π₁ (π₂ y),π₂ (π₂ y),by rw [pair_unpair,pair_unpair]⟩
  obtain ⟨pos,av,_,r,z,O,P,f,d,b,c,k,_⟩ := (paired_iff t).mp p
  exact (paired_iff t).mpr ⟨pos,av,W,r,z,O,P,f,d,b,c.trans step,k.trans step,future⟩

theorem Advance.both_keep (a : Advance w v) {i : M} (p : both (core w) i) :
    both (core v) i := ⟨a.paired_keep p.1,a.keep p.2⟩

theorem Advance.both_next (a : Advance w v) {i : M} (p : both (core w) i) :
    both (core v) (i+1) := ⟨a.paired_keep p.1,a.next p.2⟩

theorem decode (hr : Ground.Room n h l w) (p : paired (core w)) :
    ∃ H L g e s B U S x Y A, h ≤ H ∧ l ≤ L ∧ w = pack H L g e s B U ⟪S,x,Y⟫ A ∧
      ∃ d : Ground.Admits g e s B (Ground.marks n H L), 0 < H ∧
        Available d.1 H H B S ∧ ∃ W, Pair d.1 H L S x U W := by
  obtain ⟨H,L,g,e,s,B,b,hH,lL,d,rfl⟩ := hr
  obtain ⟨U,y,A,rfl⟩ : ∃ U y A, b = ⟪⟪U,y⟫,A⟫ :=
    ⟨π₁ (π₁ b),π₂ (π₁ b),π₂ b,by rw [pair_unpair,pair_unpair]⟩
  obtain ⟨S,x,Y,rfl⟩ : ∃ S x Y, y = ⟪S,x,Y⟫ :=
    ⟨π₁ y,π₁ (π₂ y),π₂ (π₂ y),by rw [pair_unpair,pair_unpair]⟩
  exact ⟨H,L,g,e,s,B,U,S,x,Y,A,hH,lL,rfl,d,(paired_iff d.1).mp p⟩

theorem paired_zero (hr : Ground.Room n h l w) (p : paired (core w)) :
    Guard.live (core w) 0 := by
  obtain ⟨H,_,_,_,_,B,U,_,_,_,_,_,_,rfl,d,pos,av,W,_,_,_,_,_,_,first,into,_,future⟩ :=
    decode hr p
  have now := (av.next first).next into
  refine (Guard.live_iff d.1).mpr ⟨pos,now,⟨W,future⟩,?_⟩
  exact (present_iff d.1 H B 0 (point d.1 U 0)).mpr
    ⟨B,.nil (now.edge.source.truncate tsub_le_self),now.edge.sep tsub_le_self zero_le⟩

theorem paired_seed (hr : Ground.Room n (h+1) l w) (A Y : M) :
    ∃ v, Ground.Room n h l v ∧ paired (core v) ∧ (∀ i, value v i = zget A i) ∧
      ∀ i ≤ n, Guard.live (core v) i := by
  obtain ⟨H,L,g,e,s,B,_,hH,lL,_,d,S,x,U,W,av,pair,all⟩ := Ground.seed hr
  have pos := (_root_.zero_lt_one.trans_le le_add_self).trans_le hH
  refine ⟨pack H L g e s B U ⟪S,x,Y⟫ A,⟨H,L,g,e,s,B,_,le_self_add.trans hH,lL,d,rfl⟩,
    (paired_iff d.1).mpr ⟨pos,av,W,pair⟩,fun i => ?_,fun i hi => ?_⟩
  · simp only [value,pack,tail,pi₂_pair]
  obtain ⟨_,_,_,_,_,_,first,into,_,future⟩ := pair
  exact (Guard.live_iff d.1).mpr ⟨pos,(av.next first).next into,⟨W,future⟩,all i hi⟩

theorem paired_declarations_open (t : Tags M) {rest : M → M → Prop}
    (dt : ℒₒᵣ-relation rest) (loc : Local rest) (f : M↓[ℒₒᵣ] ⊧ F)
    {g : M} (names : ∀ p ∈ g, ∃ i ≤ n, p = ⟪t.decl,i⟫) :
    (pairedBackend n t rest dt loc).trials.Open g := by
  let a := pairedBackend n t rest dt loc
  have empty := Ground.open_of_f n a.dispatch a.dispatch_def f
  have deq : ℒₒᵣ-relation[M] (fun i y => y = i) := by definability
  obtain ⟨A,hA⟩ := array_choice deq (show ∀ i < n+1, ∃ y, y = i from fun i _ => ⟨i,rfl⟩)
  intro h l
  obtain ⟨w,hw,_⟩ := empty (h+1) l
  obtain ⟨v,hv,pair,ev,alive⟩ := paired_seed hw A 0
  refine ⟨v,hv,fun p hp => ?_⟩
  obtain ⟨j,hj,rfl⟩ := names p hp
  change a.dispatch v ⟪a.tags.decl,j⟫
  simp only [Backend.dispatch,pi₁_pair,ite_true,declare,pi₂_pair,ev,hA j (lt_succ_iff_le.mpr hj)]
  exact ⟨pair,alive j hj⟩

end Bounded.Store.Guard

end Cardinals.Triples.Selection
end
