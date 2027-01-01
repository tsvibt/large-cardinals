module

public import Cardinals.Rank
public import Cardinals.Ineffability

/-! The derived measure at the critical point. All sets and all indexed
families are external. Their codes must be proved to belong to the level. -/
@[expose] public section

open FFL FFL.FirstOrder ZFSet
open scoped FFL.FirstOrder.SetTheory

namespace Cardinals
universe u
variable {κ θ : Ordinal.{u}}

namespace Level

/-- Store the part of a relation above the diagonal. If i < b, the unordered
pair {i,b} already determines which argument is which. -/
noncomputable def table (r : Order.succ κ < θ) (A : Set.Iio κ → Set (Set.Iio κ)) : Level θ :=
  ⟨κ.toZFSet.powerset.sep (fun z => ∃ i b : Set.Iio κ,
    i < b ∧ b ∈ A i ∧ z = ({i.val.toZFSet, b.val.toZFSet} : ZFSet)),
    mem_vonNeumann_of_subset sep_subset (mem_vonNeumann.mpr (by simpa using r))⟩

def edge (R x y : Level θ) : Prop := ∃ p ∈ R, x ∈ p ∧ y ∈ p

theorem edge_table (r : Order.succ κ < θ) (h : κ < θ)
    (A : Set.Iio κ → Set (Set.Iio κ)) {i b : Set.Iio κ} (hib : i < b) :
    edge (table r A) (point h i) (point h b) ↔ b ∈ A i := by
  constructor
  · rintro ⟨p, hp, hi, hb⟩
    rw [mem_def, table, mem_sep] at hp
    obtain ⟨_, j, a, hja, ha, he⟩ := hp
    have ij : i = j ∨ i = a := by
      rw [mem_def, he, mem_pair] at hi
      exact hi.imp (fun e => Subtype.ext (Ordinal.toZFSet_injective e))
        (fun e => Subtype.ext (Ordinal.toZFSet_injective e))
    have bj : b = j ∨ b = a := by
      rw [mem_def, he, mem_pair] at hb
      exact hb.imp (fun e => Subtype.ext (Ordinal.toZFSet_injective e))
        (fun e => Subtype.ext (Ordinal.toZFSet_injective e))
    rcases ij with rfl | rfl <;> rcases bj with rfl | rfl <;> first
      | exact ha
      | exact (lt_irrefl _ hib).elim
      | exact (lt_asymm hib hja).elim
  · intro hb
    let z : ZFSet := {i.val.toZFSet, b.val.toZFSet}
    have hz : z ∈ (table r A).val := by
      rw [table, mem_sep]
      refine ⟨mem_powerset.mpr ?_, i, b, hib, hb, rfl⟩
      intro x hx
      rcases mem_pair.mp hx with rfl | rfl
      · exact point_mem h i
      · exact point_mem h b
    have hz' : z ∈ V_ θ := (isTransitive_vonNeumann θ) _ (table r A).property hz
    exact ⟨⟨z, hz'⟩, hz, mem_pair.mpr (.inl rfl), mem_pair.mpr (.inr rfl)⟩

end Level

namespace RankMap
open Level
variable (e : RankMap κ θ)

include e in
theorem below : κ < θ := (Order.lt_succ κ).trans e.room

/-- The seed test κ ∈ j(X). -/
def Large (A : Set (Set.Iio κ)) : Prop := ord e.below ∈ e.j (code e.below A)

theorem whole : e.Large Set.univ := by
  have eq : code e.below Set.univ = ord e.below := by
    apply Level.ext
    apply ZFSet.ext
    intro x
    rw [Level.code, mem_sep]
    refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
    obtain ⟨i, hi, eq⟩ := Ordinal.mem_toZFSet_iff.mp (show x ∈ κ.toZFSet from hx)
    exact ⟨⟨i, hi⟩, Set.mem_univ _, eq.symm⟩
  rw [Large, eq]
  exact e.crit.moves

theorem upward {A B : Set (Set.Iio κ)} (hA : e.Large A) (hab : A ⊆ B) : e.Large B := by
  have sub : code e.below A ⊆ code e.below B := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := (mem_code _).mp hx
    exact (point_code _ _ _).mpr (hab hi)
  exact (e.crit.elementary.subset_iff _ _).mp sub _ hA

theorem inter_iff (A B : Set (Set.Iio κ)) :
    e.Large (A ∩ B) ↔ e.Large A ∧ e.Large B := by
  let h := e.below
  have eq : ∀ x ∈ ord h, x ∈ code h (A ∩ B) ↔ x ∈ code h A ∧ x ∈ code h B := by
    intro x hx
    obtain ⟨i, rfl⟩ := cases_mem h hx
    simp
  have map := e.crit.elementary
    “k u a b. ∀ x ∈ k, x ∈ u ↔ x ∈ a ∧ x ∈ b” ![ord h, code h (A ∩ B), code h A, code h B]
  simp [Function.comp_def] at map
  exact map.mp eq _ e.crit.moves

theorem compl_iff (A : Set (Set.Iio κ)) : e.Large Aᶜ ↔ ¬ e.Large A := by
  let h := e.below
  have eq : ∀ x ∈ ord h, x ∈ code h Aᶜ ↔ x ∉ code h A := by
    intro x hx
    obtain ⟨i, rfl⟩ := cases_mem h hx
    simp
  have map := e.crit.elementary “k u a. ∀ x ∈ k, x ∈ u ↔ x ∉ a” ![ord h, code h Aᶜ, code h A]
  simp [Function.comp_def] at map
  exact map.mp eq _ e.crit.moves

theorem tail (i : Set.Iio κ) : e.Large (Set.Ioi i) := by
  let h := e.below
  have eq : ∀ x ∈ ord h, point h i ∈ x → x ∈ code h (Set.Ioi i) := by
    intro x hx
    obtain ⟨b, rfl⟩ := cases_mem h hx
    exact fun hi => (point_code _ _ _).mpr ((point_lt _ _ _).mp hi)
  have map := e.crit.elementary “k a u. ∀ x ∈ k, a ∈ x → x ∈ u”
    ![ord h, point h i, code h (Set.Ioi i)]
  simp [Function.comp_def] at map
  apply map.mp eq _ e.crit.moves
  rw [e.crit.fixed _ (point_mem h i)]
  exact point_mem h i

/-- At the seed, all earlier indices are fixed by j. The family itself
must be transferred as a single parameter, not one assertion per index. -/
theorem diagonal (A : Set.Iio κ → Set (Set.Iio κ)) (hA : ∀ i, e.Large (A i)) :
    e.Large {b | ∀ i < b, b ∈ A i} := by
  let h := e.below
  let K := ord h
  let R := table e.room A
  let D := code h {b | ∀ i < b, b ∈ A i}
  have column (i : Set.Iio κ) : ∀ b ∈ K, point h i ∈ b →
      b ∈ code h (A i) → edge R (point h i) b := by
    intro b hb
    obtain ⟨a, rfl⟩ := cases_mem h hb
    intro hia ha
    exact (edge_table e.room h A ((point_lt h i a).mp hia)).mpr ((point_code _ _ _).mp ha)
  have seed : ∀ x ∈ K, edge (e.j R) x K := by
    intro x hx
    obtain ⟨i, rfl⟩ := cases_mem h hx
    have map := e.crit.elementary
      “k r a u. ∀ b ∈ k, a ∈ b → b ∈ u → ∃ p ∈ r, a ∈ p ∧ b ∈ p”
      ![K, R, point h i, code h (A i)]
    simp [Function.comp_def] at map
    have hc := map.mp (column i) K e.crit.moves
    rw [e.crit.fixed _ (point_mem h i)] at hc
    exact hc (point_mem h i) (hA i)
  have diag : ∀ b ∈ K, (∀ x ∈ b, edge R x b) → b ∈ D := by
    intro b hb
    obtain ⟨a, rfl⟩ := cases_mem h hb
    intro ha
    apply (point_code _ _ _).mpr
    intro i hi
    exact (edge_table e.room h A hi).mp (ha _ ((point_lt _ _ _).mpr hi))
  have map := e.crit.elementary
    “k r d. ∀ b ∈ k, (∀ x ∈ b, ∃ p ∈ r, x ∈ p ∧ b ∈ p) → b ∈ d” ![K, R, D]
  simp [Function.comp_def] at map
  exact map.mp diag K e.crit.moves seed

noncomputable def filter : Filter (Set.Iio κ) where
  sets := {A | e.Large A}
  univ_sets := e.whole
  sets_of_superset := e.upward
  inter_sets := fun hA hB => (e.inter_iff _ _).mpr ⟨hA, hB⟩

noncomputable def measure : NormalMeasure (Set.Iio κ) where
  U := Ultrafilter.ofComplNotMemIff e.filter (fun A => by
    change (¬ e.Large Aᶜ) ↔ e.Large A
    rw [e.compl_iff, not_not])
  tail := e.tail
  diagonal := e.diagonal

theorem measure_iff (A : Set (Set.Iio κ)) : A ∈ e.measure.U ↔ e.Large A := Iff.rfl

include e in
theorem positive (o : Ordinal.{u}) : Positive o (Set.univ : Set (Set.Iio κ)) :=
  e.measure.positive e.whole o

end RankMap
end Cardinals
