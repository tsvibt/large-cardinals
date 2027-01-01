module

public import Cardinals.Triples.UltraChoice
public import Cardinals.Elementary

/-! Ultrapowers of arbitrary ZFC models, including externally ill-founded
ones. Representatives are internal set functions. The ultrafilter decides
only internally definable predicates. Łoś's theorem is proved for each
standard formula, without postulating a truth predicate in the model. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I U : V}

/-- P holds throughout some member of U. Its extension need not be a set
in the model. We prove the complement law only with definability. -/
def Large (U : V) (P : V → Prop) : Prop :=
  ∃ D ∈ U, ∀ i ∈ D, P i

variable {P Q : V → Prop}

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖] in
theorem Large.mono (h : Large U P) (imp : ∀ i, P i → Q i) : Large U Q := by
  obtain ⟨D,hD,p⟩ := h
  exact ⟨D,hD,fun i hi => imp i (p i hi)⟩

namespace Ultra

variable (h : Ultra I U)
include h

theorem all_large (p : ∀ i ∈ I, P i) : Large U P := ⟨I,h.1,p⟩

theorem large_and : Large U (fun i => P i ∧ Q i) ↔ Large U P ∧ Large U Q := by
  refine ⟨fun a => ⟨a.mono (fun _ => And.left),a.mono (fun _ => And.right)⟩,?_⟩
  rintro ⟨⟨D,hD,p⟩,⟨E,hE,q⟩⟩
  exact ⟨_, h.meet hD hE,fun i hi =>
    ⟨p i (mem_inter_iff.mp hi).1, q i (mem_inter_iff.mp hi).2⟩⟩

theorem large_const (p : Prop) : Large U (fun _ => p) ↔ p := by
  constructor
  · rintro ⟨D,hD,a⟩
    obtain ⟨i,hi⟩ := h.pick hD
    exact a i hi
  · exact fun hp => h.all_large fun _ _ => hp

theorem large_not (defP : ℒₛₑₜ-predicate P) :
    Large U (fun i => ¬ P i) ↔ ¬ Large U P := by
  constructor
  · intro a b
    exact (h.large_const False).mp ((h.large_and.mpr ⟨a,b⟩).mono (fun _ x => x.1 x.2))
  · intro n
    obtain ⟨D,hD⟩ := separation_exists I P defP
    have sub : D ⊆ I := fun _ hi => ((hD _).mp hi).1
    have hc : I \ D ∈ U := by
      by_contra hc
      exact n ⟨D,(h.2.2.2.2 D sub).mpr hc,fun _ hi => ((hD _).mp hi).2⟩
    refine ⟨_,hc,fun i hi pi => ?_⟩
    obtain ⟨hI,nd⟩ := mem_sdiff_iff.mp hi
    exact nd ((hD _).mpr ⟨hI,pi⟩)

theorem large_or (defP : ℒₛₑₜ-predicate P) :
    Large U (fun i => P i ∨ Q i) ↔ Large U P ∨ Large U Q := by
  constructor
  · intro p
    by_cases a : Large U P
    · exact .inl a
    exact .inr ((h.large_and.mpr ⟨p,(h.large_not defP).mpr a⟩).mono
      (fun _ b => b.1.resolve_left b.2))
  · rintro (a|b)
    · exact a.mono (fun _ => Or.inl)
    · exact b.mono (fun _ => Or.inr)

end Ultra

/-- A set-coded total function on the carrier. -/
structure Graph (I : V) where
  code : V
  total : ∃ Y : V, code ∈ Y ^ I

namespace Graph

def read (f : Graph I) (i : V) : V := f.code ‘ i

instance read_definable (f : Graph I) : ℒₛₑₜ-function₁ f.read := by
  unfold read
  definability

theorem exists_of_def (I : V) (f : V → V) (defF : ℒₛₑₜ-function₁ f) :
    ∃ g : Graph I, ∀ i ∈ I, g.read i = f i := by
  obtain ⟨Y,g,hg,r⟩ := internal_choice I (fun i y => y = f i) (by definability)
  exact ⟨⟨g,Y,hg⟩,fun i hi => r i hi ⟨_,rfl⟩⟩

def ofDef (I : V) (f : V → V) (defF : ℒₛₑₜ-function₁ f) : Graph I :=
  (exists_of_def I f defF).choose

theorem read_ofDef (f : V → V) (defF : ℒₛₑₜ-function₁ f) (i : V) (hi : i ∈ I) :
    (ofDef I f defF).read i = f i :=
  (exists_of_def I f defF).choose_spec i hi

def const (I a : V) : Graph I := ofDef I (fun _ => a) (by definability)

theorem read_const (a i : V) (hi : i ∈ I) : (const I a).read i = a :=
  read_ofDef _ _ i hi

theorem read_cons {n : ℕ} (f : Graph I) (e : Fin n → Graph I) (i : V) :
    (fun j => ((f :> e) j).read i) = (f.read i :> fun j => (e j).read i) :=
  Matrix.comp_vecCons' (fun g : Graph I => g.read i) f e

end Graph

namespace Ultra
variable (h : Ultra I U)
include h

theorem large_ex (R : V → V → Prop) (defR : ℒₛₑₜ-relation R) :
    Large U (fun i => ∃ y, R i y) ↔ ∃ f : Graph I, Large U (fun i => R i (f.read i)) := by
  constructor
  · rintro ⟨D,hD,p⟩
    obtain ⟨Y,f,hf,r⟩ := internal_choice I R defR
    exact ⟨⟨f,Y,hf⟩,D,hD,fun i hi => r i ((h.2.1 D hD).1 i hi) (p i hi)⟩
  · rintro ⟨f,p⟩
    exact p.mono (fun i a => ⟨f.read i,a⟩)

theorem large_all (R : V → V → Prop) (defR : ℒₛₑₜ-relation R) :
    Large U (fun i => ∀ y, R i y) ↔ ∀ f : Graph I, Large U (fun i => R i (f.read i)) := by
  refine ⟨fun p f => p.mono (fun i a => a (f.read i)),?_⟩
  intro p
  by_contra bad
  have n := (h.large_not (P := fun i => ∀ y, R i y) (by definability)).mpr bad
  obtain ⟨f,hf⟩ := (h.large_ex (fun i y => ¬R i y) (by definability)).mp
    (n.mono (fun _ hn => not_forall.mp hn))
  exact (h.large_const False).mp ((h.large_and.mpr ⟨hf,p f⟩).mono (fun _ x => x.1 x.2))

/-- Equality modulo the internal ultrafilter. -/
def equiv : Setoid (Graph I) where
  r f g := Large U (fun i => f.read i = g.read i)
  iseqv := by
    refine ⟨fun _ => h.all_large (fun _ _ => rfl),fun a => a.mono (fun _ => Eq.symm),?_⟩
    exact fun a b => (h.large_and.mpr ⟨a,b⟩).mono (fun _ p => p.1.trans p.2)

def Model (_h : Ultra I U) := Quotient _h.equiv

def mk (f : Graph I) : h.Model := Quotient.mk h.equiv f

instance : Nonempty h.Model := ⟨h.mk (Graph.const I ∅)⟩

theorem surj (a : h.Model) : ∃ f, h.mk f = a := Quotient.exists_rep a

theorem mk_eq (f g : Graph I) :
    h.mk f = h.mk g ↔ Large U (fun i => f.read i = g.read i) :=
  ⟨fun e => Quotient.exact e,fun e => Quotient.sound e⟩

theorem mem_congr {f g f' g' : Graph I} (a : h.equiv.r f f') (b : h.equiv.r g g') :
    Large U (fun i => f.read i ∈ g.read i) → Large U (fun i => f'.read i ∈ g'.read i) := by
  intro p
  refine (h.large_and.mpr ⟨p,h.large_and.mpr ⟨a,b⟩⟩).mono ?_
  intro i d
  rw [← d.2.1,← d.2.2]
  exact d.1

instance : SetStructure h.Model where
  mem := Quotient.lift₂ (s₁ := h.equiv) (s₂ := h.equiv)
    (fun g f => Large U (fun i => f.read i ∈ g.read i))
    (fun _ _ _ _ a b => propext ⟨h.mem_congr b a,
      h.mem_congr (h.equiv.symm b) (h.equiv.symm a)⟩)

theorem mk_mem (f g : Graph I) :
    h.mk f ∈ h.mk g ↔ Large U (fun i => f.read i ∈ g.read i) := Iff.rfl


omit h [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖] in
theorem eval_def {n : ℕ} (φ : SetTheorySemisentence n) :
    (ℒₛₑₜ).Definable (fun e : Fin n → V => V ⊧/e φ) :=
  (show Defined (fun e : Fin n → V => V ⊧/e φ) φ from ⟨fun _ => Iff.rfl⟩).to_definable

omit h in
theorem at_def {n : ℕ} (φ : SetTheorySemisentence n) (e : Fin n → Graph I) :
    ℒₛₑₜ-predicate (fun i => V ⊧/(fun j => (e j).read i) φ) :=
  Language.Definable.substitution (f := fun j w => (e j).read (w 0))
    (eval_def φ) (fun j => (e j).read_definable)

omit h in
theorem body_def {n : ℕ} (φ : SetTheorySemisentence (n+1)) (e : Fin n → Graph I) :
    ℒₛₑₜ-relation (fun i y => V ⊧/(y :> fun j => (e j).read i) φ) := by
  apply Language.Definable.substitution
    (f := fun j (w : Fin 2 → V) => (w 1 :> fun k => (e k).read (w 0)) j)
    (eval_def φ)
  intro j
  cases j using Fin.cases with
  | zero => simp only [Matrix.cons_val_zero]; definability
  | succ j => simp only [Matrix.cons_val_succ]; definability

omit h in
theorem bound_term {n : ℕ} (t : SetTheorySemiterm Empty n) : ∃ j, t = #j := by
  cases t with
  | bvar j => exact ⟨j,rfl⟩
  | fvar x => cases x
  | func f => cases f

theorem atom {n k : ℕ} (r : Language.Set.Rel k) (t : Fin k → SetTheorySemiterm Empty n)
    (e : Fin n → Graph I) :
    (h.Model ⊧/(h.mk ∘ e) (Semiformula.rel r t)) ↔
      Large U (fun i => V ⊧/(fun j => (e j).read i) (Semiformula.rel r t)) := by
  cases r with
  | eq =>
    change Semiterm.val (h.mk ∘ e) Empty.elim (t 0) =
        Semiterm.val (h.mk ∘ e) Empty.elim (t 1) ↔ Large U (fun i =>
        Semiterm.val (fun j => (e j).read i) Empty.elim (t 0) =
          Semiterm.val (fun j => (e j).read i) Empty.elim (t 1))
    obtain ⟨a,ha⟩ := bound_term (t 0)
    obtain ⟨b,hb⟩ := bound_term (t 1)
    rw [ha,hb]
    exact h.mk_eq (e a) (e b)
  | mem =>
    change Semiterm.val (h.mk ∘ e) Empty.elim (t 0) ∈
        Semiterm.val (h.mk ∘ e) Empty.elim (t 1) ↔ Large U (fun i =>
        Semiterm.val (fun j => (e j).read i) Empty.elim (t 0) ∈
          Semiterm.val (fun j => (e j).read i) Empty.elim (t 1))
    obtain ⟨a,ha⟩ := bound_term (t 0)
    obtain ⟨b,hb⟩ := bound_term (t 1)
    rw [ha,hb]
    exact h.mk_mem (e a) (e b)

/-- Łoś's theorem for the actual quotient, with arbitrary finite assignments
of representatives. All uniform witnesses in the quantifier steps are
set-coded functions of the source model. -/
theorem los {n : ℕ} (φ : SetTheorySemisentence n) (e : Fin n → Graph I) :
    (h.Model ⊧/(h.mk ∘ e) φ) ↔ Large U (fun i => V ⊧/(fun j => (e j).read i) φ) := by
  induction φ with
  | verum => exact (h.large_const True).symm
  | falsum => exact (h.large_const False).symm
  | rel r t => exact h.atom r t e
  | nrel r t =>
    exact (not_congr (h.atom r t e)).trans (h.large_not (at_def (.rel r t) e)).symm
  | and φ ψ l r => exact (and_congr (l e) (r e)).trans h.large_and.symm
  | or φ ψ l r => exact (or_congr (l e) (r e)).trans (h.large_or (at_def φ e)).symm
  | all φ ih =>
    change (∀ x : h.Model, h.Model ⊧/(x :> h.mk ∘ e) φ) ↔ _
    refine Iff.trans ?_ (h.large_all _ (body_def φ e)).symm
    have step (f : Graph I) : (h.Model ⊧/(h.mk f :> h.mk ∘ e) φ) ↔
        Large U (fun i => V ⊧/(f.read i :> fun j => (e j).read i) φ) := by
      simpa only [Function.comp_def, Matrix.comp_vecCons' h.mk,
        Graph.read_cons] using ih (f :> e)
    constructor
    · exact fun p f => (step f).mp (p _)
    · intro p x
      obtain ⟨f,rfl⟩ := h.surj x
      exact (step f).mpr (p f)
  | exs φ ih =>
    change (∃ x : h.Model, h.Model ⊧/(x :> h.mk ∘ e) φ) ↔ _
    refine Iff.trans ?_ (h.large_ex _ (body_def φ e)).symm
    have step (f : Graph I) : (h.Model ⊧/(h.mk f :> h.mk ∘ e) φ) ↔
        Large U (fun i => V ⊧/(f.read i :> fun j => (e j).read i) φ) := by
      simpa only [Function.comp_def, Matrix.comp_vecCons' h.mk,
        Graph.read_cons] using ih (f :> e)
    constructor
    · rintro ⟨x,p⟩
      obtain ⟨f,rfl⟩ := h.surj x
      exact ⟨f,(step f).mp p⟩
    · rintro ⟨f,p⟩
      exact ⟨_,(step f).mpr p⟩


/-- The diagonal embedding. -/
def j (a : V) : h.Model := h.mk (Graph.const I a)

theorem elementary : Elementary h.j := by
  intro n φ e
  have eq (i : V) (hi : i ∈ I) :
      (fun r => (Graph.const I (e r)).read i) = e :=
    funext (fun r => Graph.read_const (e r) i hi)
  apply Iff.trans _ (h.los φ (Graph.const I ∘ e)).symm
  constructor
  · intro p
    apply h.all_large
    intro i hi
    simpa only [Function.comp_def, eq i hi] using p
  · rintro ⟨D,hD,p⟩
    obtain ⟨i,hi⟩ := h.pick hD
    simpa only [Function.comp_def, eq i ((h.2.1 _ hD).1 i hi)] using p i hi

instance model_zfc : h.Model↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := by
  constructor
  intro σ hσ
  exact h.elementary.equiv.models.mp (Theory.models V 𝗭𝗙𝗖 hσ)

end Ultra
end Cardinals.Triples.Huge
end
