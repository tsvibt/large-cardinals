module

public import Cardinals.Triples.InternalChains

/-!
# Classical truth clauses after selection

The command clause is needed only for the indicated instances on names.
An eligible tuple of names is different from a tuple satisfying all the
qualification tests. In particular the existential calculation never asks
for a truth clause at an unqualified tuple.

The formulas for conjunction, existential quantification and guards are
the signed commands in §2 of the two-copies draft. No inference in this file
splits a selected conjunction at a single finite column.
-/

@[expose] public section
noncomputable section

namespace Cardinals.Triples.Selection

variable {M : Type*} {S : M → Prop} {c a : M}

/-- Selection of a command with a named tuple z. -/
def Command (S : M → Prop) (c : M) (eligible : M → Prop) (premises : M → M → Prop) : Prop :=
  S c ↔ ¬∃ z, eligible z ∧ ∀ p, premises z p → S p

/-- A command without bound variables. -/
def Denies (S : M → Prop) (c : M) (P : M → Prop) : Prop :=
  S c ↔ ¬∀ p, P p → S p

theorem Command.unbound {z₀ : M} {P : M → Prop}
    (h : Command S c (fun z => z = z₀) (fun _ => P)) : Denies S c P := by
  simpa only [Command, exists_eq_left, Denies] using h

/-- The command rejecting a single test. -/
def Rejects (S : M → Prop) (c a : M) : Prop := Denies S c (fun p => p = a)

theorem Rejects.iff (h : Rejects S c a) : S c ↔ ¬S a := by
  simpa only [Rejects, Denies, forall_eq] using h

/-- Tests indexed by a domain, including an internal initial segment. -/
def family {ι : Type*} (I : ι → Prop) (f : ι → M) (p : M) : Prop :=
  ∃ i, I i ∧ p = f i

theorem Denies.family_iff {ι : Type*} {I : ι → Prop} {f : ι → M}
    (h : Denies S c (family I f)) : S c ↔ ¬∀ i, I i → S (f i) := by
  refine Iff.trans h (not_congr ?_)
  constructor
  · exact fun hp i hi => hp _ ⟨i,hi,rfl⟩
  · rintro hi _ ⟨i,h,rfl⟩
    exact hi i h

/-- Include one more test after the qualifications G. -/
def withTest (G : M → Prop) (a p : M) : Prop := G p ∨ p = a

theorem withTest_iff {G : M → Prop} :
    (∀ p, withTest G a p → S p) ↔ (∀ p, G p → S p) ∧ S a := by
  constructor
  · exact fun h => ⟨fun p hp => h p (.inl hp),h _ (.inr rfl)⟩
  · rintro ⟨g,k⟩ p (h|rfl)
    · exact g p h
    · exact k

/-- Codes of the two tests of a formula at a tuple of named arguments. -/
structure SignCodes (M : Type*) where
  pos : M
  neg : M

def SignCodes.flip (A : SignCodes M) : SignCodes M := ⟨A.neg,A.pos⟩

/-- The two signs give opposite answers to a specified question. -/
structure Reads (S : M → Prop) (A : SignCodes M) (P : Prop) : Prop where
  pos : S A.pos ↔ P
  neg : S A.neg ↔ ¬P

namespace Reads

variable {A B : SignCodes M} {P Q : Prop}

theorem congr (h : Reads S A P) (e : P ↔ Q) : Reads S A Q :=
  ⟨h.pos.trans e,h.neg.trans (not_congr e)⟩

theorem complement (h : Reads S A P) : S A.neg ↔ ¬S A.pos :=
  h.neg.trans (not_congr h.pos.symm)

/-- Opposite signs cannot coexist. The exclusion of two rejections forces
one sign to be selected. The positive answer itself then serves as truth. -/
theorem of_exclusions {k k' : M} (hp : Rejects S k A.pos) (hn : Rejects S k' A.neg)
    (opp : ¬(S A.pos ∧ S A.neg)) (both : ¬(S k ∧ S k')) : Reads S A (S A.pos) := by
  refine ⟨Iff.rfl,fun h n => opp ⟨n,h⟩,fun n => ?_⟩
  by_contra h
  exact both ⟨hp.iff.mpr n,hn.iff.mpr h⟩

theorem flip (h : Reads S A P) : Reads S A.flip (¬P) :=
  ⟨h.neg,h.pos.trans not_not.symm⟩

/-- D⁺ = K[(aᵢ)ᵢ] and D⁻ = [(Ka'ᵢ)ᵢ]. -/
theorem conjunction {ι : Type*} {I : ι → Prop} {A : ι → SignCodes M}
    {P : ι → Prop} {K : ι → M}
    (inner : Denies S c (family I fun i => (A i).pos))
    (outer : Rejects S B.pos c)
    (reject : ∀ i, I i → Rejects S (K i) (A i).neg)
    (negative : Denies S B.neg (family I K))
    (terms : ∀ i, I i → Reads S (A i) (P i)) :
    Reads S B (∀ i, I i → P i) := by
  constructor
  · refine outer.iff.trans ((not_congr inner.family_iff).trans (not_not.trans ?_))
    exact forall_congr' fun i => forall_congr' fun h => (terms i h).pos
  · refine negative.family_iff.trans (not_congr ?_)
    exact forall_congr' fun i => forall_congr' fun h =>
      (reject i h).iff.trans ((not_congr (terms i h).neg).trans not_not)

/-- D⁺ = K[z; G(z), a(z)] and D⁻ = [z; G(z), Ka'(z)].
Only the fully qualified names have to satisfy the constituent laws. -/
theorem existential {eligible : M → Prop} {G : M → M → Prop}
    {A : M → SignCodes M} {P : M → Prop} {K : M → M}
    (inner : Command S c eligible (fun z => withTest (G z) (A z).pos))
    (outer : Rejects S B.pos c)
    (reject : ∀ z, eligible z → (∀ p, G z p → S p) → Rejects S (K z) (A z).neg)
    (negative : Command S B.neg eligible (fun z => withTest (G z) (K z)))
    (terms : ∀ z, eligible z → (∀ p, G z p → S p) → Reads S (A z) (P z)) :
    Reads S B (∃ z, eligible z ∧ (∀ p, G z p → S p) ∧ P z) := by
  constructor
  · refine outer.iff.trans ((not_congr inner).trans (not_not.trans ?_))
    refine exists_congr fun z => and_congr_right fun hz => withTest_iff.trans ?_
    exact and_congr_right fun g => (terms z hz g).pos
  · refine Iff.trans negative (not_congr ?_)
    refine exists_congr fun z => and_congr_right fun hz => withTest_iff.trans ?_
    exact and_congr_right fun g =>
      (reject z hz g).iff.trans ((not_congr (terms z hz g).neg).trans not_not)

/-- B⁺ = K[E,D⁺] and B⁻ = [E,KD⁻]. Eligibility can fail, in which
case the positive sign is absent and the negative sign is present. -/
theorem guarded {E : M → Prop} {k : M}
    (inner : Denies S c (withTest E A.pos))
    (outer : Rejects S B.pos c)
    (reject : (∀ p, E p → S p) → Rejects S k A.neg)
    (negative : Denies S B.neg (withTest E k))
    (term : (∀ p, E p → S p) → Reads S A P) :
    Reads S B ((∀ p, E p → S p) ∧ P) := by
  constructor
  · refine outer.iff.trans ((not_congr inner).trans (not_not.trans (withTest_iff.trans ?_)))
    exact and_congr_right fun e => (term e).pos
  · refine Iff.trans negative (not_congr (withTest_iff.trans ?_))
    exact and_congr_right fun e =>
      (reject e).iff.trans ((not_congr (term e).neg).trans not_not)

end Reads

/-- Two exclusions involving the rejections imply exact agreement. -/
theorem agree_of_exclusions {b ka kb : M}
    (ha : Rejects S ka a) (hb : Rejects S kb b)
    (first : ¬(S b ∧ S ka)) (second : ¬(S a ∧ S kb)) : S a ↔ S b := by
  constructor
  · intro sa
    by_contra nb
    exact second ⟨sa,hb.iff.mpr nb⟩
  · intro sb
    by_contra na
    exact first ⟨sb,ha.iff.mpr na⟩

/-- Apply the two record closures in §3 to arbitrary named arguments,
including those introduced after the record. R and B are respectively
the positive reading and the guarded formula test on the two arguments.
No truth or qualification hypothesis is required outside the lower range. -/
theorem record_comprehension {X : Type*} {below : X → Prop} {P : X → X → Prop}
    {R B KR KB : X → X → M}
    (range : ∀ x y, S (R x y) → below x ∧ below y)
    (truth : ∀ x y, below x → below y → (S (B x y) ↔ P x y))
    (kr : ∀ x y, below x → below y → Rejects S (KR x y) (R x y))
    (kb : ∀ x y, below x → below y → Rejects S (KB x y) (B x y))
    (first : ∀ x y, below x → below y → ¬(S (B x y) ∧ S (KR x y)))
    (second : ∀ x y, below x → below y → ¬(S (R x y) ∧ S (KB x y))) :
    ∀ x y, S (R x y) ↔ below x ∧ below y ∧ P x y := by
  intro x y
  have read (hx : below x) (hy : below y) : S (R x y) ↔ P x y :=
    (agree_of_exclusions (kr x y hx hy) (kb x y hx hy)
      (first x y hx hy) (second x y hx hy)).trans (truth x y hx hy)
  constructor
  · intro r
    obtain ⟨hx,hy⟩ := range x y r
    exact ⟨hx,hy,(read hx hy).mp r⟩
  · rintro ⟨hx,hy,h⟩
    exact (read hx hy).mpr h

section Arrays
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open Language IsMapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def arrayTests (n w : V) := family (fun i => i < n) (zget w)

theorem arrayTests.bound {n w p : V} (hp : arrayTests n w p) : p < w + 1 := by
  obtain ⟨i,_,rfl⟩ := hp
  exact lt_succ_iff_le.mpr (Code.get_le _ _)

theorem arrayTests.defined (n w : V) : ℒₒᵣ-predicate (arrayTests n w) := by
  have dz : ℒₒᵣ-function₂[V] zget := FFL.FirstOrder.Defined.to_definable ⟨zget_defined.df⟩
  unfold arrayTests family
  definability

/-- A conjunction on three coded arrays of tests. The length is internal,
so this applies to empty and nonstandard arrays without unfolding them. -/
theorem Reads.array {T : V → Prop} {d : SignCodes V} {n u v k b : V} {P : V → Prop}
    (inner : Denies T b (arrayTests n u))
    (outer : Rejects T d.pos b)
    (reject : ∀ i < n, Rejects T (zget k i) (zget v i))
    (negative : Denies T d.neg (arrayTests n k))
    (terms : ∀ i < n, Reads T ⟨zget u i,zget v i⟩ (P i)) :
    Reads T d (∀ i < n, P i) :=
  Reads.conjunction (I := fun i => i < n) (A := fun i => ⟨zget u i,zget v i⟩)
    inner outer reject negative terms

end Arrays

end Cardinals.Triples.Selection
end
