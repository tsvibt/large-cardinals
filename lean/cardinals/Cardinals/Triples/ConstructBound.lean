module

public import Cardinals.Triples.ConstructClass

/-! Every family indexed by a set has its first witnesses in one listed
range. The relation may use arbitrary parameters in the ambient ZF model. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Construct
open OrdinalRun Catalogue
set_option maxHeartbeats 3000000
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem hits (S : SetTheorySemisentence 2) (R : V → V → Prop) (df : ℒₛₑₜ-relation R) :
    ℒₛₑₜ-relation (fun x a => ∃ y : V, At S a y ∧ R x y) := by definability

private theorem first_hit (S : SetTheorySemisentence 2) (R T : V → V → Prop)
    (df : ℒₛₑₜ-relation R) (dt : ℒₛₑₜ-relation T) :
    ℒₛₑₜ-relation (fun x y => R x y ∧ ∃ a : V, At S a y ∧ ∀ b ∈ a, ¬ T x b) := by definability

theorem bound (ops : List Operation) (X : V) (R : V → V → Prop) (df : ℒₛₑₜ-relation R) :
    ∃ B : V, Member ops B ∧ ∀ x ∈ X, (∃ y, Member ops y ∧ R x y) → ∃ y ∈ B, R x y := by
  let S := step (program ops)
  let T (x a : V) := ∃ y : V, At S a y ∧ R x y
  have dT : ℒₛₑₜ-relation T := hits S R df
  let L (x y : V) := R x y ∧ ∃ a : V, At S a y ∧ ∀ b ∈ a, ¬ T x b
  have dL : ℒₛₑₜ-relation L := first_hit S R T df dT
  have uniq (x y z : V) (p : L x y) (q : L x z) : y = z := by
    obtain ⟨ry,a,h,ha⟩ := p
    obtain ⟨rz,b,k,hb⟩ := q
    have o (i u : V) (e : At S i u) : IsOrdinal i := by
      obtain ⟨_,_,m,_⟩ := e
      exact Seq.isOrdinal_of_mem_lh m
    have := o a y h
    have := o b z k
    rcases IsOrdinal.mem_trichotomy a b with lt|rfl|gt
    · exact (hb a lt ⟨y,h,ry⟩).elim
    · exact At.unique (functional (deterministic ops)) h k
    exact (ha b gt ⟨z,k,rz⟩).elim
  obtain ⟨Y,m⟩ := partial_range X L dL (fun x _ => uniq x)
  obtain ⟨f,_,_,c,cov⟩ := cover ops Y
  refine ⟨_,c,?_⟩
  rintro x hx ⟨y,⟨i,e⟩,ry⟩
  have oi : IsOrdinal i := by
    obtain ⟨_,_,hi,_⟩ := e
    exact Seq.isOrdinal_of_mem_lh hi
  obtain ⟨a,⟨z,hz,rz⟩,least⟩ := exists_minimal (T x) (Language.DefinableRel.comp (P := T) (Language.DefinableFunction.const x) (Language.DefinableFunction.projection 0))
    ⟨⟨i,oi⟩,y,e,ry⟩
  refine ⟨z,cov z ((m z).mpr ⟨x,hx,rz,a,hz,?_⟩) ⟨a,hz⟩,rz⟩
  intro b hb bad
  have sub : a.val ⊆ b := least ⟨b,IsOrdinal.of_mem (h := a.ordinal) hb⟩ bad
  exact mem_irrefl _ (sub _ hb)

end Cardinals.Triples.Construct
end
