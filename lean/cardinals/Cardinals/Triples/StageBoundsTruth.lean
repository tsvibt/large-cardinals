module

public import Cardinals.Triples.StageBoundsSyntax

/-! Sufficient conditions on ordinary tuples for a bounded internal
truth value. Only fixed leaves use agreement with standard semantics. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.StageUnion
open Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Profile.Matrix
open Code.Internal.MatrixPA.Tuples (bound_position)
set_option maxHeartbeats 4000000

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {p q N : V} {j : ℕ}
open IsMapping
variable {E : V → V → Prop} {H : V → V → V → Prop} {Dom : V → Prop}
  {α : Type} [SetStructure α] {W : Profile.Matrix.Presentation E Dom α}

structure Valid (W : Profile.Matrix.Presentation E Dom α) (H : V → V → V → Prop)
    (N : V) (j : ℕ) (p : V) (R : (Fin j → α) → Prop) : Prop where
  form : Form j p
  read : ∀ {I : V} {e : Fin j → α}, NamesFor W I e → p+j ≤ N → R e → H p j I

namespace Valid
variable {R S : (Fin j → α) → Prop} (sat : Truth N E H Dom)
include sat

theorem fixed (W : Profile.Matrix.Presentation E Dom α) (φ : SetTheorySemisentence j) :
    Valid W H N j ⌜φ⌝ (fun e => α ⊧/e φ) :=
  ⟨Form.fixed _,fun names bd => (sat.read_standard φ names bd).mpr⟩

theorem conj (h : Valid W H N j p R) (g : Valid W H N j q S) :
    Valid W H N j (qqAnd p q) (fun e => R e ∧ S e) := by
  refine ⟨h.form.and g.form,?_⟩
  intro I e names bd r
  exact (sat.conj _ _ _ I bd h.form.1 g.form.1).mpr
    ⟨h.read names (subBudget bd (by simp)) r.1,g.read names (subBudget bd (by simp)) r.2⟩

omit sat in
private theorem negative (φ : SetTheorySemisentence j) :
    (⌜∼φ⌝ : V) = neg ℒₛₑₜ ⌜φ⌝ := by
  simp only [Sentence.quote_def, LogicalConnective.HomClass.map_neg]
  exact congrArg Bootstrapping.Semiformula.val (LCWQIsoGödelQuote.neg _)

theorem guard (φ : SetTheorySemisentence j) (g : Valid W H N j q S) :
    Valid W H N j (imp ℒₛₑₜ ⌜φ⌝ q) (fun e => (α ⊧/e φ) → S e) := by
  refine ⟨Form.implication φ g.form,?_⟩
  intro I e names bd r
  unfold imp at bd ⊢
  rw [← negative] at bd ⊢
  apply (sat.disj _ _ _ I bd (Sentence.quote_isSemiformula _) g.form.1).mpr
  by_cases t : α ⊧/e φ
  · exact .inr (g.read names (subBudget bd (by simp)) (r t))
  exact .inl ((sat.read_standard (∼φ) names (subBudget bd (by simp))).mpr (by simpa using t))

theorem all (j : ℕ) {T : (Fin (j+1) → α) → Prop} (h : Valid W H N (j+1) p T) :
    Valid W H N j (qqAll p) (fun e => ∀ x, T (x :> e)) := by
  refine ⟨Form.all j h.form,?_⟩
  intro I e names bd r
  have sf := h.form.1
  rw [Nat.cast_succ] at sf
  apply (sat.all _ _ I bd sf).mpr
  intro x hx
  have t := h.read (names.push hx) (by rw [Nat.cast_succ]; exact bindBudget bd (by simp)) (r _)
  rwa [Nat.cast_succ] at t

theorem exs (j : ℕ) {T : (Fin (j+1) → α) → Prop} (h : Valid W H N (j+1) p T) :
    Valid W H N j (qqExs p) (fun e => ∃ x, T (x :> e)) := by
  refine ⟨Form.exs j h.form,?_⟩
  rintro I e names bd ⟨u,r⟩
  have sf := h.form.1
  rw [Nat.cast_succ] at sf
  apply (sat.exs _ _ I bd sf).mpr
  obtain ⟨x,hx,rfl⟩ := W.onto u
  have t := h.read (names.push hx) (by rw [Nat.cast_succ]; exact bindBudget bd (by simp)) r
  exact ⟨x,hx,by rwa [Nat.cast_succ] at t⟩

variable {T : (Fin 2 → α) → Prop}

theorem up (h : Valid W H N 2 p T) (cost : p+2 ≤ N) :
    Valid W H N 7 p (fun e => T ![e 0,e 1]) := by
  refine ⟨h.form.up,?_⟩
  intro I e names bd r
  have sub : NamesFor W I ![e 0,e 1] := by
    intro i
    have hi : i = 0 ∨ i = 1 := by decide +revert
    rcases hi with rfl | rfl
    · exact names 0
    exact names 1
  have t := h.read sub (by simpa using cost) r
  have hp : (ℒₛₑₜ).IsSemisentence 2 p := by simpa [Form] using h.form
  have one : (1 : V) < ((7 : ℕ) : V) := by norm_num
  have v := terms_at (_root_.zero_lt_one.trans one) one
  have eq := sat.substitute (I := I) (J := I) (by
    intro i hi
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hi) with rfl | rfl <;>
      simp [addrVal,bound_position]) (.inr hp) v hp.isSemiformula cost
      (by rwa [identity_subst h.form])
  rw [identity_subst h.form] at eq
  exact eq.mpr (by simpa using t)

theorem diagonal (j : ℕ) (h : Valid W H N 2 p T) (cost : p+2 ≤ N) :
    Valid W H N (j+1) (subst ℒₛₑₜ ↑diagonalVec p) (fun e => T ![e 0,e 0]) := by
  refine ⟨h.form.diagonal j,?_⟩
  intro I e names bd r
  rw [diagonal_vec] at bd ⊢
  obtain ⟨hx,ex⟩ := names 0
  simp only [Fin.val_zero,Nat.cast_zero] at hx ex
  have empty : NamesFor W 0 ![] := fun i => Fin.elim0 i
  have sub : NamesFor W (prepend (zget I 0) (prepend (zget I 0) 0)) ![e 0,e 0] := by
    rw [← ex]
    exact (empty.push hx).push hx
  have t := h.read sub (by simpa using cost) r
  have hp : (ℒₛₑₜ).IsSemisentence 2 p := by simpa [Form] using h.form
  have lt : (0 : V) < ((j+1 : ℕ) : V) := by simp
  apply (sat.substitute (I := prepend (zget I 0) (prepend (zget I 0) 0))
    (J := I) _ (.inr hp) (terms_at lt lt) hp.isSemiformula cost bd).mpr
  · simpa using t
  intro i hi
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hi) with rfl | rfl <;>
    simp [addrVal,bound_position,hd_addr,addr1]

theorem place {T : (Fin 1 → α) → Prop} (h : Valid W H N 1 p T) (cost : p+1 ≤ N) :
    Valid W H N 2 (subst ℒₛₑₜ ↑successVec p) (fun e => T ![e 0]) := by
  refine ⟨h.form.place,?_⟩
  intro I e names bd r
  have sub : NamesFor W I ![e 0] := by
    intro i
    have hi : i = 0 := by decide +revert
    subst i
    exact names 0
  have t := h.read sub (by simpa using cost) r
  have hp : (ℒₛₑₜ).IsSemisentence 1 p := by simpa [Form] using h.form
  have v : IsSemitermVec ℒₛₑₜ 1 ((2 : ℕ) : V) (successVec : V) := by simp [success_vec]
  apply (sat.substitute (I := I) (J := I) _ (.inr hp) v hp.isSemiformula cost bd).mpr
  · simpa using t
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  simp [success_vec,addrVal,bound_position]

end Valid
end Cardinals.Triples.StageUnion
end
