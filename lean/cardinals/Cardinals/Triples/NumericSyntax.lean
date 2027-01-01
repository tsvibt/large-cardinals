module

public import Cardinals.Triples.BoundedDispatch

/-!
# Signed numerical tests in the ground language

One extra tag suffices for the two comparisons and the two equations.
The three slots in a token are names. For a comparison the last slot
repeats the second. The negative command needs the declarations for
the three slots and offers the positive token as its only alternative.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.Numeric
open Language Classical

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Only the reserved token tag and the corresponding negative command
requests override the residual language. -/
structure Extension (n : M) extends Backend n where
  tag : M
  apart : tag ≠ tags.decl
  fresh : ∀ b, tag ≠ tags.search b

def tags (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Tags M where
  decl := 0
  search b := if b then 1+1 else 1
  distinct := (lt_add_one (1 : M)).ne
  separate b := by
    cases b
    · exact zero_ne_one
    exact (lt_of_le_of_lt zero_le (lt_add_one (1 : M))).ne

variable {n : M}

/-- Choose the new tag above all three reserved tags. A caller with
additional instructions can instead supply its own unused tag. -/
def extend (a : Backend n) : Extension n where
  toBackend := a
  tag := a.tags.decl + (a.tags.search true + a.tags.search false) + 1
  apart := (le_self_add.trans_lt (lt_add_one _)).ne'
  fresh b := by
    cases b
    · exact ((le_trans le_add_self le_add_self).trans_lt (lt_add_one _)).ne'
    exact ((le_trans le_self_add le_add_self).trans_lt (lt_add_one _)).ne'

/-- A pair of bits picks the assertion. The first bit distinguishes
comparisons from graph tests, the second distinguishes the two cases. -/
def atom (op x y z : M) : Prop :=
  (π₁ op = 0 → (π₂ op = 0 → x = y) ∧ (π₂ op ≠ 0 → x < y)) ∧
  (π₁ op ≠ 0 → (π₂ op = 0 → z = x + y) ∧ (π₂ op ≠ 0 → z = x * y))

theorem atom_def : ℒₒᵣ-relation₄[M] atom := by
  unfold atom
  definability

def signed (w p : M) : Prop :=
  π₁ (tail 1 p) ≠ 0 ↔ atom (π₁ (tail 2 p)) (value w (π₁ (tail 3 p)))
    (value w (π₁ (tail 4 p))) (value w (tail 5 p))

theorem signed_def : ℒₒᵣ-relation[M] signed := by
  have := value_def (M := M)
  have := atom_def (M := M)
  have := tail_def (M := M) 1
  have := tail_def (M := M) 2
  have := tail_def (M := M) 3
  have := tail_def (M := M) 4
  have := tail_def (M := M) 5
  unfold signed
  definability

theorem signed_local : Local (M := M) signed := by
  intro w v p _ agree ok
  unfold signed
  rw [agree _ ((pi₁_le_self _).trans (tail_le 3 p)),
    agree _ ((pi₁_le_self _).trans (tail_le 4 p)),agree _ (tail_le 5 p)]
  exact ok

namespace Extension
variable (a : Extension n)

def check (w p : M) := if π₁ p = a.tag then signed w p else a.rest w p

theorem check_def : ℒₒᵣ-relation a.check := by
  have := signed_def (M := M)
  have := a.restDef
  have d : ℒₒᵣ-relation[M] (fun w p =>
      (π₁ p = a.tag → signed w p) ∧ (π₁ p ≠ a.tag → a.rest w p)) := by definability
  apply d.of_iff
  intro v
  by_cases h : π₁ (v 1) = a.tag <;> simp [check,h]

theorem check_local : Local a.check := by
  intro w v p e h
  unfold check
  split
  · exact signed_local w v p e h
  exact a.locality w v p e h

def backend : Backend n :=
  { a.toBackend with rest := a.check, restDef := a.check_def, locality := a.check_local }

theorem keep {w v p : M} (values : ∀ i, value w i = value v i)
    (rest : a.rest w p → a.rest v p) : a.backend.rest w p → a.backend.rest v p := by
  change a.check w p → a.check v p
  unfold check
  split
  · simp only [signed,values,imp_self]
  exact rest

theorem unchanged {p : M} (hp : π₁ p ≠ a.tag) (w : M) :
    a.backend.dispatch w p ↔ a.toBackend.dispatch w p := by
  simp [Backend.dispatch,backend,check,hp]

theorem decode {p : M} (hp : π₁ p = a.tag) (w : M) :
    a.backend.dispatch w p ↔ signed w p := by
  have sep : π₁ p ≠ a.backend.tags.decl := hp ▸ a.apart
  have search : ∀ b, π₁ p ≠ a.backend.tags.search b := fun b => hp ▸ a.fresh b
  rw [a.backend.dispatch_other sep search]
  change a.check w p ↔ _
  simp [check,hp]

/-- r is a command request with the reserved tag and negative sign. -/
def active (r : M) := π₁ r = 0 ∧ π₁ (π₂ r) = a.tag ∧ π₁ (tail 2 r) = 0

theorem active_def : ℒₒᵣ-predicate a.active := by
  have := tail_def (M := M) 2
  unfold active
  definability

def needs (r : M) : M :=
  insert ⟪a.tags.decl,π₁ (tail 4 r)⟫
    (insert ⟪a.tags.decl,π₁ (tail 5 r)⟫ (insert ⟪a.tags.decl,tail 6 r⟫ ∅))

def result (r : M) : M := insert ⟪a.tag,1,tail 3 r⟫ ∅

attribute [local instance] insert_fn

theorem needs_def : ℒₒᵣ-function₁ a.needs := by
  have := tail_def (M := M) 4
  have := tail_def (M := M) 5
  have := tail_def (M := M) 6
  unfold needs
  apply DefinableFunction₂.comp (F := insert)
  · definability
  apply DefinableFunction₂.comp (F := insert)
  · definability
  apply DefinableFunction₂.comp (F := insert)
  · definability
  infer_instance

theorem result_def : ℒₒᵣ-function₁ a.result := by
  have := tail_def (M := M) 3
  unfold result
  apply DefinableFunction₂.comp (F := insert)
  · definability
  infer_instance

def requests (Q : Requests M) : Requests M where
  need r := if a.active r then a.needs r else Q.need r
  eligible r z := a.active r ∨ Q.eligible r z
  package r z := if a.active r then a.result r else Q.package r z
  needDef := by
    have := a.active_def
    have := a.needs_def
    have := Q.needDef
    have d : ℒₒᵣ-relation[M] (fun y r => (a.active r → y = a.needs r) ∧
        (¬a.active r → y = Q.need r)) := by definability
    apply d.of_iff
    intro v
    change v 0 = (if a.active (v 1) then _ else _) ↔ _
    by_cases h : a.active (v 1) <;> simp [h]
  eligibleDef := by
    have := a.active_def
    have := Q.eligibleDef
    apply Definable.or
    · apply DefinablePred.comp (P := a.active); infer_instance
    apply DefinableRel.comp (P := Q.eligible) <;> infer_instance
  packageDef := by
    have := a.active_def
    have := a.result_def
    have := Q.packageDef
    have d : ℒₒᵣ-relation₃[M] (fun y r i => (a.active r → y = a.result r) ∧
        (¬a.active r → y = Q.package r i)) := by definability
    apply d.of_iff
    intro v
    change v 0 = (if a.active (v 1) then _ else _) ↔ _
    by_cases h : a.active (v 1) <;> simp [h]

abbrev full (Q : Requests M) := program a.tags (a.requests Q)
abbrev bot (Q : Requests M) := a.backend.bot (a.requests Q)

theorem inactive (Q : Requests M) {r : M} (h : ¬a.active r) :
    (a.requests Q).need r = Q.need r ∧
    (∀ z, (a.requests Q).eligible r z ↔ Q.eligible r z) ∧
    ∀ z, (a.requests Q).package r z = Q.package r z := by
  simp [requests,h]

theorem record (Q : Requests M) (r : M) :
    (a.requests Q).need ⟪1,r⟫ = Q.need ⟪1,r⟫ ∧
    (∀ z, (a.requests Q).eligible ⟪1,r⟫ z ↔ Q.eligible ⟪1,r⟫ z) ∧
    ∀ z, (a.requests Q).package ⟪1,r⟫ z = Q.package ⟪1,r⟫ z :=
  a.inactive Q (by simp [active])

theorem zero (Q : Requests M) (e : a.tags.decl = 0) :
    (a.requests Q).need ⟪0,0⟫ = Q.need ⟪0,0⟫ ∧
    (∀ z, (a.requests Q).eligible ⟪0,0⟫ z ↔ Q.eligible ⟪0,0⟫ z) ∧
    ∀ z, (a.requests Q).package ⟪0,0⟫ z = Q.package ⟪0,0⟫ z := by
  have h := a.apart
  rw [e] at h
  exact a.inactive Q (by simp [active,pi₁_zero,h.symm])

end Extension
end Cardinals.Triples.Selection.Bounded.Store.Numeric
end
