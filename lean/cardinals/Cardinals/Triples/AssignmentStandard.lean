module

public import Cardinals.Triples.AssignmentMatrices

/-!
# Reading standard set formulas on the quotient of names

The interpretation can have many codes for one set. A surjection on
names and the two atomic truth clauses suffice. No external induction
over an internally coded scheme matrix is used here.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open SetTheory

namespace Names

/-- A presentation of a membership structure by the named objects.
The value of an invalid name is irrelevant. -/
structure Presents (D : Names M) (R : M → M → M → Prop) (V : Type*) [SetStructure V] where
  obj : M → V
  onto : ∀ u, ∃ x, D.name x ∧ obj x = u
  equal : ∀ {x y}, D.name x → D.name y → (R 0 x y ↔ obj x = obj y)
  member : ∀ {x y}, D.name x → D.name y → (R 1 x y ↔ obj x ∈ obj y)

namespace Presents
variable {D : Names M} {A : Logic ℒₛₑₜ M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] (s : D.Presents R V) (a : D.Reads A R)
    {j : ℕ} {x e : M}

def tuple (j : ℕ) (e : M) : Fin j → V := fun i => s.obj (D.bound e (i : ℕ))

theorem tuple_push (j : ℕ) (hx : D.name x) (e : M) :
    s.tuple (j+1) (push x e) = s.obj x :> s.tuple j e := by
  funext i
  cases i using Fin.cases with
  | zero => simp [tuple,D.read_eq hx]
  | succ i => simp [tuple]

theorem term (t : ClosedSemiterm ℒₛₑₜ j) (e : M) :
    s.obj (D.val e ⌜t⌝) = t.val (s.tuple j e) Empty.elim := by
  cases t with
  | bvar i => rw [Semiterm.empty_quote_bvar, val_bvar]; rfl
  | fvar x => exact Empty.elim x
  | func r _ => exact Empty.elim r

include a

private theorem positive (r : (ℒₛₑₜ).Rel 2) (v : Fin 2 → ClosedSemiterm ℒₛₑₜ j) (e : M) :
    A.sat e ⌜FFL.FirstOrder.Semiformula.rel r v⌝ ↔
      (V ⊧/(s.tuple j e) (FFL.FirstOrder.Semiformula.rel r v)) := by
  have vec : IsSemitermVec ℒₛₑₜ 2 (j : M) ?[⌜v 0⌝,⌜v 1⌝] := by
    have h := SemitermVec.isSemitermVec
      (fun i : Fin 2 => (⌜v i⌝ : Bootstrapping.Semiterm M ℒₛₑₜ j))
    rw [Nat.cast_ofNat] at h
    exact h
  cases r with
  | eq =>
    have hr : (ℒₛₑₜ).IsRel (2 : M) 0 := by
      change M ⊧/![(2 : M),0] (“a b. a = 2 ∧ (b = 0 ∨ b = 1)” : ArithmeticSemisentence 2)
      simp
    change A.sat e (qqRel ((2 : ℕ) : M) ((0 : ℕ) : M) ?[⌜v 0⌝,⌜v 1⌝]) ↔
      (v 0).val (s.tuple j e) Empty.elim = (v 1).val (s.tuple j e) Empty.elim
    simp only [Nat.cast_ofNat,Nat.cast_zero]
    rw [a.binary hr vec,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero,
      s.equal (D.val_name _ _) (D.val_name _ _),s.term,s.term]
  | mem =>
    have hr : (ℒₛₑₜ).IsRel (2 : M) 1 := by
      change M ⊧/![(2 : M),1] (“a b. a = 2 ∧ (b = 0 ∨ b = 1)” : ArithmeticSemisentence 2)
      simp
    change A.sat e (qqRel ((2 : ℕ) : M) ((1 : ℕ) : M) ?[⌜v 0⌝,⌜v 1⌝]) ↔
      (v 0).val (s.tuple j e) Empty.elim ∈ (v 1).val (s.tuple j e) Empty.elim
    simp only [Nat.cast_ofNat,Nat.cast_one]
    rw [a.binary hr vec,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_zero,
      s.member (D.val_name _ _) (D.val_name _ _),s.term,s.term]

theorem standard (φ : SetTheorySemisentence j) (e : M) :
    A.sat e ⌜φ⌝ ↔ (V ⊧/(s.tuple j e) φ) := by
  induction φ using FFL.FirstOrder.Semiformula.rec' generalizing e with
  | hrel r v =>
    cases r
    · exact s.positive a .eq v e
    · exact s.positive a .mem v e
  | hnrel r v =>
    let pos := FFL.FirstOrder.Semiformula.rel r v
    have hp := Sentence.quote_isSemiformula (V := M) pos
    have c := A.complement (a.ok _ e) hp
    have negEq : (⌜FFL.FirstOrder.Semiformula.nrel r v⌝ : M) = neg ℒₛₑₜ ⌜pos⌝ := by
      unfold pos
      rw [Sentence.quote_def,Sentence.quote_def]
      simp
      exact (neg_rel (codeIn_rel_quote r) (SemitermVec.isSemitermVec _).isUTerm).symm
    rw [negEq,c]
    cases r
    · exact not_congr (s.positive a .eq v e)
    · exact not_congr (s.positive a .mem v e)
  | hverum => exact iff_of_true (A.verum (a.ok 0 e)) (by simp)
  | hfalsum => exact iff_of_false (A.falsum (a.ok 0 e)) (by simp)
  | hand p q ih ig =>
    rw [Sentence.quote_and,A.conj (a.ok _ e) (Sentence.quote_isSemiformula p)
      (Sentence.quote_isSemiformula q)]
    exact and_congr (ih e) (ig e)
  | hor p q ih ig =>
    rw [Sentence.quote_or,A.disj (a.ok _ e) (Sentence.quote_isSemiformula p)
      (Sentence.quote_isSemiformula q)]
    exact or_congr (ih e) (ig e)
  | hall p ih =>
    have hp := Sentence.quote_isSemiformula (V := M) p
    rw [Nat.cast_add,Nat.cast_one] at hp
    rw [Sentence.quote_all,A.univ (a.ok _ e) hp]
    constructor
    · intro h u
      obtain ⟨x,hx,rfl⟩ := s.onto u
      have hit := h x ((a.names _).mpr hx)
      rw [a.binder,ih,s.tuple_push _ hx] at hit
      exact hit
    intro h x hx
    rw [a.binder,ih,s.tuple_push _ ((a.names _).mp hx)]
    exact h (s.obj x)
  | hexs p ih =>
    have hp := Sentence.quote_isSemiformula (V := M) p
    rw [Nat.cast_add,Nat.cast_one] at hp
    rw [Sentence.quote_ex,A.ex (a.ok _ e) hp]
    constructor
    · rintro ⟨x,hx,hit⟩
      rw [a.binder,ih,s.tuple_push _ ((a.names _).mp hx)] at hit
      exact ⟨_,hit⟩
    rintro ⟨u,hit⟩
    obtain ⟨x,hx,rfl⟩ := s.onto u
    refine ⟨x,(a.names _).mpr hx,?_⟩
    rw [a.binder,ih,s.tuple_push _ hx]
    exact hit

include s in
theorem sentence [Nonempty V] (φ : SetTheorySentence) (e : M) : A.sat e ⌜φ⌝ ↔ V↓[ℒₛₑₜ] ⊧ φ := by
  have eq : s.tuple 0 e = ![] := Subsingleton.elim _ _
  rw [s.standard a,eq]
  rfl

end Presents
end Names

end Cardinals.Triples.Selection
end
