module

public import Foundation.FirstOrder.SetTheory.Ordinal
public import Foundation.FirstOrder.SetTheory.FunctionSet
public import Cardinals.Triples.Huge

/-!
# Finiteness in a membership structure

Use closure under insertion to perform induction inside the model.
An internal finite set can have infinitely many members in Lean.
-/
@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Internal
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

def Small (S : V) : Prop :=
  ∀ U : V, ∅ ∈ U → (∀ t ∈ U, ∀ x ∈ S, insert x t ∈ U) → S ∈ U

instance small_definable : ℒₛₑₜ-predicate[V] Small := by
  unfold Small
  definability

namespace Small
variable {S T : V}

theorem empty : Small (∅ : V) := fun _ h _ => h

theorem add (h : Small S) (x : V) : Small (insert x S) := by
  intro U u step
  exact step _ (h U u (fun t ht y hy => step t ht y (by simp [hy]))) x (by simp)

/-- Only use induction with definable predicates on internal subsets. -/
theorem induction (hs : Small S) (P : V → Prop) (d : ℒₛₑₜ-predicate P)
    (zero : P ∅) (step : ∀ t : V, t ⊆ S → P t → ∀ x ∈ S, P (insert x t)) : P S := by
  obtain ⟨U,u⟩ := separation_exists (℘ S) P d
  apply ((u S).mp (hs U ((u _).mpr ⟨by simp,zero⟩) ?_)).2
  intro t ht x hx
  obtain ⟨s,p⟩ := (u t).mp ht
  have sub := mem_power_iff.mp s
  refine (u _).mpr ⟨mem_power_iff.mpr ?_,step t sub p x hx⟩
  intro y hy
  rcases mem_insert.mp hy with rfl | h
  · exact hx
  · exact sub y h

theorem union (hs : Small S) (ht : Small T) : Small (S ∪ T) := by
  refine hs.induction (fun t => Small (t ∪ T)) (by definability) (by simpa) ?_
  intro t _ h x _
  have e : (insert x t ∪ T) = insert x (t ∪ T) := by ext; simp
  rw [e]
  exact h.add x

theorem singleton (x : V) : Small ({x} : V) := by
  simpa using (empty (V := V)).add x

theorem of_nat {n : V} (hn : n ∈ (ω : V)) : Small n := by
  exact naturalNumber_induction Small small_definable empty
    (fun a _ h => h.add a) _ hn

/-- An internal finite family of obligations can be met simultaneously
when each can be met separately and binary union preserves admissibility. -/
theorem collect (hs : Small S) (C : V → Prop) (R : V → V → Prop)
    (dc : ℒₛₑₜ-predicate C) (dr : ℒₛₑₜ-relation R)
    (emptyC : C ∅) (merge : ∀ A B, C A → C B → C (A ∪ B))
    (mono : ∀ x A B, A ⊆ B → R x A → R x B)
    (each : ∀ x ∈ S, ∃ A, C A ∧ R x A) :
    ∃ A, C A ∧ ∀ x ∈ S, R x A := by
  refine hs.induction (fun t => ∃ A, C A ∧ ∀ x ∈ t, R x A) (by definability)
    ⟨∅,emptyC,by simp⟩ ?_
  rintro t _ ⟨A,a,h⟩ x hx
  obtain ⟨B,b,r⟩ := each x hx
  refine ⟨_,merge A B a b,?_⟩
  intro y hy
  rcases mem_insert.mp hy with rfl | yt
  · exact mono y B _ (fun z hz => by simp [hz]) r
  · exact mono y A _ (fun z hz => by simp [hz]) (h y yt)

theorem subset (ht : Small T) (sub : S ⊆ T) : Small S := by
  have h : Small (T ∩ S) := by
    refine ht.induction (fun t => Small (t ∩ S)) (by definability) (by simpa using empty (V := V)) ?_
    intro t _ h x _
    by_cases hx : x ∈ S
    · have e : insert x t ∩ S = insert x (t ∩ S) := by
        ext y
        simp only [mem_inter_iff, mem_insert]
        grind
      rw [e]
      exact h.add x
    · have e : insert x t ∩ S = t ∩ S := by
        ext y
        simp only [mem_inter_iff, mem_insert]
        grind
      rwa [e]
  have e : T ∩ S = S := by
    ext y
    exact mem_inter_iff.trans ⟨And.right,fun hy => ⟨sub y hy,hy⟩⟩
  rwa [e] at h

/-- No choice principle is needed for images. -/
theorem map (hs : Small S) (f : V → V) (df : ℒₛₑₜ-function₁ f) :
    ∃ T : V, Small T ∧ ∀ y, y ∈ T ↔ ∃ x ∈ S, y = f x := by
  refine hs.induction (fun t => ∃ T : V, Small T ∧ ∀ y, y ∈ T ↔ ∃ x ∈ t, y = f x)
    (by definability) ⟨∅,empty,by simp⟩ ?_
  rintro t _ ⟨T,s,h⟩ x _
  refine ⟨_,s.add (f x),?_⟩
  intro y
  simp only [mem_insert,h]
  constructor
  · rintro (rfl|⟨a,ha,rfl⟩)
    · exact ⟨x,.inl rfl,rfl⟩
    · exact ⟨a,.inr ha,rfl⟩
  · rintro ⟨a,rfl|ha,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨a,ha,rfl⟩

theorem enumerate (hs : Small S) : ∃ n ∈ (ω : V), ∃ f, Huge.Bij f n S := by
  refine hs.induction (fun t => ∃ n ∈ (ω : V), ∃ f, Huge.Bij f n t)
    (by unfold Huge.Bij; definability) ⟨∅,empty_mem_ω,∅,by simp,Injective.empty,range_empty⟩ ?_
  rintro t _ ⟨n,hn,f,hf,inj,ran⟩ x _
  by_cases hx : x ∈ t
  · rw [insert_eq_self_of_mem hx]
    exact ⟨n,hn,f,hf,inj,ran⟩
  have ne : n ∉ domain f := by rw [domain_eq_of_mem_function hf]; exact mem_irrefl _
  have nx : x ∉ range f := by rwa [ran]
  have inst : IsFunction f := IsFunction.of_mem hf
  let g := insert ⟨n,x⟩ₖ f
  have fg : IsFunction g := IsFunction.insert f n x ne
  have dg : domain g = succ n := by simp [g,domain_eq_of_mem_function hf,succ]
  have rg : range g = insert x t := by simp [g,ran]
  refine ⟨succ n,ω_succ_closed hn,g,?_,?_,rg⟩
  · simpa only [dg,rg] using IsFunction.mem_function g
  intro i j y hi hj
  replace hi : i = n ∧ y = x ∨ ⟨i,y⟩ₖ ∈ f := by simpa [g] using hi
  replace hj : j = n ∧ y = x ∨ ⟨j,y⟩ₖ ∈ f := by simpa [g] using hj
  rcases hi with ⟨rfl,rfl⟩ | hi
  · rcases hj with ⟨rfl,_⟩ | hj
    · rfl
    · exact (nx (mem_range_of_kpair_mem hj)).elim
  rcases hj with ⟨rfl,rfl⟩ | hj
  · exact (nx (mem_range_of_kpair_mem hi)).elim
  · exact inj _ _ _ hi hj

end Small

end Cardinals.Triples.Internal
end
