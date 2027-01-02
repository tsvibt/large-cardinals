module

public import Cardinals.Triples.StageBoundsTruth
public import Cardinals.Triples.StageSupportInner

/-! Read a variable support into the actual recursive constructor and
then into the two substitutions in the assertion. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.StageUnion
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Profile.Matrix
set_option maxHeartbeats 4000000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {p q N : V} {j : ℕ}
open IsMapping
variable {E : V → V → Prop} {H : V → V → V → Prop} {Dom : V → Prop}
  {α : Type} [SetStructure α] {W : Profile.Matrix.Presentation E Dom α}

open StageSupport Construct
variable [Nonempty α] [α↓[ℒₛₑₜ] ⊧* 𝗭]
  {n : α} {i : V} (sat : Truth N E H Dom)

def Diagonal (n : α) (e : Fin 2 → α) := e 0 = e 1 ∧ Full n (e 0) (e 0)

omit [Nonempty α] [α↓[ℒₛₑₜ] ⊧* 𝗭] in
private theorem inputs_eq (u v d x R k a : α) (h : α ⊧/![u,v,d,x,R,k,a] inputs) :
    u = x ∧ v = x := by
  simp [inputs, Fin.forall_fin_succ] at h
  exact h

include sat

theorem initial (W : Profile.Matrix.Presentation E Dom α) (n : α) :
    Valid W H N 2 (testCode 0) (Diagonal n) := by
  rw [show testCode (0 : V) = ⌜strongThroughDef⌝ from recursion.result_zero _]
  refine ⟨Form.fixed _,?_⟩
  intro I e names bd r
  apply (sat.read_standard _ names bd).mpr
  rw [Matrix.fun_eq_vec_two e,← r.1]
  exact (StageSupport.split _ _ r.2).1

theorem advance (h : Valid W H N 2 (testCode i) (Diagonal n)) (cost : testCode i+2 ≤ N) :
    Valid W H N 2 (testCode (i+1)) (Diagonal (succ n)) := by
  have lower := Valid.all sat 5 (Valid.all sat 6 (Valid.guard sat inputs (h.up sat cost)))
  have line := Valid.guard sat memberPair (Valid.conj sat lower (Valid.fixed sat W hits))
  have step := Valid.exs sat 2 (Valid.conj sat (Valid.fixed sat W rootPair)
    (Valid.all sat 3 (Valid.all sat 4 line)))
  rw [test_succ]
  refine ⟨step.form,?_⟩
  intro I e names bd r
  apply step.read names bd
  have ok : IsOrdinal (e 0) := by
    have g := (strongThrough_iff _ _).mp (StageSupport.split _ _ r.2).1
    obtain ⟨T,t,f⟩ := g
    exact (f _ _ t).1.1
  obtain ⟨S,root,s⟩ := StageSupport.slice _ _ r.2
  refine ⟨S,?_,?_⟩
  · simpa [rootPair,r.1.symm] using root
  intro x d pair
  have q : ⟨x,d⟩ₖ ∈ S := by simpa [memberPair] using pair
  obtain ⟨prev,move⟩ := s _ _ q
  constructor
  · intro v u eq
    obtain ⟨rfl,rfl⟩ := inputs_eq u v d x S (e 0) (e 1) eq
    exact ⟨rfl,prev⟩
  simpa [hits,allSets] using move

theorem read_code (h : Valid W H N 2 (testCode i) (Diagonal n))
    (tc : testCode i+2 ≤ N) (sc : successCode (testCode i)+1 ≤ N)
    (cc : code i ≤ N) (on' : IsOrdinal n) (rich : Rich α) (I : V) : H (code i) 0 I := by
  have first := Valid.all sat 1 (Valid.guard sat bound (Valid.exs sat 2
    (Valid.conj sat (Valid.fixed sat W inSet)
      (Valid.conj sat (Valid.fixed sat W larger) (Valid.diagonal sat 2 h tc)))))
  have second := Valid.all sat 1 (Valid.guard sat club (Valid.all sat 2
    (Valid.guard sat boundClub (Valid.exs sat 3 (Valid.conj sat (Valid.fixed sat W inClub)
      (Valid.conj sat (Valid.fixed sat W largerClub) (Valid.diagonal sat 3 h tc)))))))
  have success := Valid.conj sat (Valid.diagonal sat 0 h tc) (Valid.conj sat first second)
  have stage := Valid.all sat 0 (Valid.guard sat ord (Valid.exs sat 1
    (Valid.conj sat (Valid.fixed sat W above) (Valid.place sat success sc))))
  have names : NamesFor W I ![] := fun i => Fin.elim0 i
  have bd : code i+((0 : ℕ) : V) ≤ N := by simpa using cc
  rw [← Nat.cast_zero (R := V)]
  apply stage.read names bd
  simp [ord,above,Diagonal,bound,inSet,larger,club,boundClub,inClub,largerClub]
  intro a oa
  obtain ⟨k,ak,t,u,d⟩ := rich n on' a oa
  exact ⟨k,ak,t,u,fun C => d C trivial⟩

end Cardinals.Triples.StageUnion
end
