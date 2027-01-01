module

public import Cardinals.Triples.InternalGeneration

/-!
# The generation theorem in the pure membership language

The family is coded by four sets. Graph evaluation and Kuratowski pairs
supply the operations. Well-foundedness quantifies over sets of the model.
Finiteness is expressed by a bijection from a member of its ω.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Internal
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The insertion definition agrees with internal enumeration, including
enumerations whose length is nonstandard. -/
theorem Small.iff_bij {S : V} : Small S ↔ ∃ n ∈ (ω : V), ∃ f, Huge.Bij f n S := by
  refine ⟨Small.enumerate,?_⟩
  rintro ⟨n,hn,f,hf,_,ran⟩
  obtain ⟨T,sm,im⟩ := (Small.of_nat hn).map (fun x => f ‘ x) (by definability)
  have eq : T = S := by
    ext y
    rw [im,← ran,mem_range_iff]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,_,h⟩ := exists_of_mem_function hf x hx
      exact ⟨x,by rwa [Huge.value_eq hf h]⟩
    · rintro ⟨x,h⟩
      exact ⟨x,(mem_of_mem_functions hf h).1,(Huge.value_eq hf h).symm⟩
  exact eq ▸ sm

def Small.dfn : SetTheorySemisentence 1 :=
  f“S. ∃ n ∈ !isω, ∃ f, !Huge.Bij.dfn f n S”

instance Small.defined : ℒₛₑₜ-predicate[V] Small via Small.dfn :=
  ⟨fun _ => by simp [dfn,iff_bij]⟩

def mul.dfn : SetTheorySemisentence 4 :=
  f“z m x y. z = !value.dfn m (!kpair.dfn x y)”

instance mul.defined : ℒₛₑₜ-function₃[V] mul via mul.dfn :=
  ⟨fun _ => by simp [dfn,mul]⟩

def Closed.dfn : SetTheorySemisentence 3 :=
  f“e m G. e ∈ G ∧ ∀ x ∈ G, ∀ y ∈ G, !mul.dfn m x y ∈ G”

instance Closed.defined : ℒₛₑₜ-relation₃[V] Closed via Closed.dfn :=
  ⟨fun _ => by simp [dfn,Closed]⟩

def Child.dfn : SetTheorySemisentence 5 :=
  f“A e m z x. x ≠ e ∧ ∃ y ∈ A, z = !mul.dfn m x y”

instance Child.defined : Defined (fun v : Fin 5 → V =>
    Child (v 0) (v 1) (v 2) (v 3) (v 4)) Child.dfn :=
  ⟨fun _ => by simp [dfn,Child]⟩

def Descends.dfn : SetTheorySemisentence 3 :=
  “A e m. ∀ S, S ⊆ A → !isNonempty S → ∃ z ∈ S, ∀ x ∈ S, ¬ !Child.dfn A e m x z”

theorem descends_iff {A e m : V} :
    Descends A e m ↔ ∀ S : V, S ⊆ A → IsNonempty S →
      ∃ z ∈ S, ∀ x ∈ S, ¬Child A e m x z :=
  ⟨fun h => h.wf,fun h => ⟨h⟩⟩

instance Descends.defined : ℒₛₑₜ-relation₃[V] Descends via Descends.dfn :=
  ⟨fun _ => by simp [dfn,descends_iff]⟩

def Factors.dfn : SetTheorySemisentence 8 :=
  f“A e m x B u p f. !value.dfn p e = e ∧
    (∀ y ∈ A, !value.dfn p y ∈ B) ∧
    (∀ y ∈ A, ∀ z ∈ A, !value.dfn p (!mul.dfn m y z) =
      !mul.dfn u (!value.dfn p y) (!value.dfn p z)) ∧
    (∀ y ∈ A, !mul.dfn m x y = !value.dfn f (!value.dfn p y))”

theorem factors_iff {A e m x B u p f : V} :
    Factors A e m x B u p f ↔
      p ‘ e = e ∧ (∀ y ∈ A, p ‘ y ∈ B) ∧
      (∀ y ∈ A, ∀ z ∈ A, p ‘ (mul m y z) = mul u (p ‘ y) (p ‘ z)) ∧
      (∀ y ∈ A, mul m x y = f ‘ (p ‘ y)) :=
  ⟨fun h => ⟨h.unit,h.maps,h.hom,h.reply⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

instance Factors.defined : Defined (fun v : Fin 8 → V =>
    Factors (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) Factors.dfn :=
  ⟨fun _ => by simp [dfn,factors_iff]⟩

/-- Naming the four graph values first leaves the eight inputs to Factors
as plain variables. -/
def Factored (I E M e : V) : Prop :=
  ∀ i ∈ I, ∀ x ∈ E ‘ i, x ≠ e → ∃ j ∈ I, j ∈ i ∧
    ∃ p f, Factors (E ‘ i) e (M ‘ i) x (E ‘ j) (M ‘ j) p f

def Factored.dfn : SetTheorySemisentence 4 :=
  “I E M e. ∀ i ∈ I, ∀ A, !value.dfn A E i → ∀ x ∈ A, x ≠ e →
    ∃ j ∈ I, j ∈ i ∧ ∃ m B u, !value.dfn m M i ∧ !value.dfn B E j ∧
      !value.dfn u M j ∧ ∃ p f, !Factors.dfn A e m x B u p f”

instance Factored.defined : ℒₛₑₜ-relation₄[V] Factored via Factored.dfn :=
  ⟨fun _ => by simp [dfn,Factored]⟩

def Family.dfn : SetTheorySemisentence 4 :=
  f“I E M e.
    (∀ i ∈ I, !Closed.dfn e (!value.dfn M i) (!value.dfn E i)) ∧
    (∀ i ∈ I, ∀ x ∈ !value.dfn E i, !mul.dfn (!value.dfn M i) e x = x) ∧
    (∀ i ∈ I, !Descends.dfn (!value.dfn E i) e (!value.dfn M i)) ∧
    !Factored.dfn I E M e”

theorem family_iff {I E M e : V} :
    Family I E M e ↔
      (∀ i ∈ I, Closed e (M ‘ i) (E ‘ i)) ∧
      (∀ i ∈ I, ∀ x ∈ E ‘ i, mul (M ‘ i) e x = x) ∧
      (∀ i ∈ I, Descends (E ‘ i) e (M ‘ i)) ∧
      Factored I E M e :=
  ⟨fun h => ⟨h.closed,h.unit,h.descent,h.factor⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

instance Family.defined : ℒₛₑₜ-relation₄[V] Family via Family.dfn :=
  ⟨fun _ => by simp [dfn,family_iff]⟩

def LocallyFinite.dfn : SetTheorySemisentence 3 :=
  “A e m. ∀ S, S ⊆ A → !Small.dfn S →
    ∃ T, !Small.dfn T ∧ T ⊆ A ∧ S ⊆ T ∧ !Closed.dfn e m T”

instance LocallyFinite.defined : ℒₛₑₜ-relation₃[V] LocallyFinite via LocallyFinite.dfn :=
  ⟨fun _ => by simp [dfn,LocallyFinite]⟩

def generationSentence : SetTheorySentence :=
  f“∀ I E M e, !Family.dfn I E M e →
    ∀ i ∈ I, !LocallyFinite.dfn (!value.dfn E i) e (!value.dfn M i)”

theorem generation_iff :
    (V↓[ℒₛₑₜ] ⊧ generationSentence) ↔ ∀ I E M e : V, Family I E M e →
      ∀ i ∈ I, LocallyFinite (E ‘ i) e (M ‘ i) := by
  simp [generationSentence]

theorem generation_in_Z : 𝗭 ⊢ generationSentence := by
  apply SetTheory.complete.{0}
  intro U _ _ _
  exact generation_iff.mpr (fun _ _ _ _ h _ hi => h.finite hi)

end Cardinals.Triples.Internal
