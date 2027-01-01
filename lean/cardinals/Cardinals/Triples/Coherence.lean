module

public import Cardinals.Blocks
public import Cardinals.Elementary

/-!
# The semantic rules for iterated ineffability

Sections 3–4 of *Full-domain triples and iterated ineffability* use lower lists and
an upper copy. A row selected at the cutoff determines a homogeneous subset of the
lower reservoir. Membership agreement for the new answer and transfer of its
single-cutoff definition then propagate the hit.

The statements here concern sets in Lean. They isolate exactly what is required of
a copy in one rule. There is no global copying map or hypothesis of a fixed target
throughout a play. The final section proves the Locality and Separation lemmas in arbitrary
Zermelo models. The construction of these models and the compilation of the rules
into finite commands are separate obligations.
-/

@[expose] public section

open Set Ordinal
namespace Cardinals.Triples.ListStep
universe u v

section Lower
variable {α : Type u} [LinearOrder α]

/-- Equation (4) of the draft. Entries at and above the index are ignored. -/
def answer (Y : Set α) (f : α → Set α) (A : Set α) :=
  {b ∈ Y | ∀ i < b, i ∈ f b ↔ i ∈ A}

theorem answer_subset (Y : Set α) (f : α → Set α) (A : Set α) :
    answer Y f A ⊆ Y := fun _ h => h.1

theorem coherent_answer (Y : Set α) (f : α → Set α) (A : Set α) :
    Coherent f (answer Y f A) :=
  fun _ ha _ hb hab i hi => (ha.2 i hi).trans (hb.2 i (hi.trans hab)).symm

/-- Any coherent set lies on one branch, even if the set has a greatest element. -/
theorem exists_branch {f : α → Set α} {Y H : Set α} (h : H ⊆ Y) (c : Coherent f H) :
    ∃ A, H ⊆ answer Y f A := by
  refine ⟨{i | ∃ b ∈ H, i < b ∧ i ∈ f b}, ?_⟩
  intro a ha
  refine ⟨h ha, fun i hi => ⟨fun u => ⟨a, ha, hi, u⟩, ?_⟩⟩
  rintro ⟨b, hb, hbi, v⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (c a ha b hb hab i hi).mpr v
  · exact v
  · exact (c b hb a ha hba i hbi).mp v

/-- A normal form for the entire successor challenge, with only the defining
subset left to choose. -/
theorem thin_iff_answer {P : Set α → Prop} (mono : ∀ ⦃Y Z⦄, Y ⊆ Z → P Y → P Z)
    (Y : Set α) : Thin P Y ↔ ∀ f, ∃ A, P (answer Y f A) := by
  constructor
  · intro t f
    obtain ⟨H, h, c, p⟩ := t f
    obtain ⟨A, sub⟩ := exists_branch h c
    exact ⟨A, mono sub p⟩
  · intro t f
    obtain ⟨A, p⟩ := t f
    exact ⟨_, answer_subset Y f A, coherent_answer Y f A, p⟩

/-- The finite and block residuals encode precisely the positive-set iteration. -/
theorem residual_eq (b n : ℕ) :
    (Rounds (Blocks b) n : Set α → Prop) = Positive (ω * b + n : Ordinal.{v}) := by
  rw [← rounds_eq, blocks_eq.{v}]

/-- A bad list is chosen before its copied row. Every such row defeats the
remaining challenge. -/
theorem fail_succ {b n : ℕ} {Y : Set α} :
    ¬ Rounds (Blocks b) (n + 1) Y ↔
      ∃ f, ∀ A, ¬ Rounds (Blocks b) n (answer Y f A) := by
  rw [Rounds, residual_eq.{u,0}, thin_iff_answer (fun _ _ sub p => p.mono sub)]
  simp only [not_forall, not_exists]

/-- One may choose a nonzero length at a limit, even if zero already fails. -/
theorem fail_limit {b : ℕ} {Y : Set α} :
    ¬ Blocks (b + 1) Y ↔ ∃ m, 0 < m ∧ ¬ Rounds (Blocks b) m Y := by
  rw [Blocks, not_forall]
  constructor
  · rintro ⟨n, bad⟩
    refine ⟨n + 1, Nat.succ_pos _, ?_⟩
    rw [residual_eq.{u,0}] at bad ⊢
    exact fun good => bad (good.lower (add_le_add_right (by simp) _))
  · rintro ⟨n, _, bad⟩
    exact ⟨n, bad⟩

end Lower

section Copy
variable {β : Type u} [LinearOrder β] {κ : β}

/-- Read the old bits of an upper set. -/
def trace (κ : β) (S : Set β) : Set (Iio κ) := Subtype.val ⁻¹' S

/-- Read the old bits of all old rows of an upper list. -/
def restrictList (κ : β) (f : β → Set β) (b : Iio κ) := trace κ (f b.val)

/-- The copied reservoir is allowed to have arbitrary entries above the cutoff. -/
theorem trace_answer (Y : Set β) (f : β → Set β) (A : Set β) :
    trace κ (answer Y f A) = answer (trace κ Y) (restrictList κ f) (trace κ A) := by
  ext b
  constructor
  · intro h
    exact ⟨h.1, fun i hi => h.2 i.val hi⟩
  · intro h
    exact ⟨h.1, fun i hi => h.2 ⟨i, hi.trans b.property⟩ hi⟩

/-- Exact hit criterion. Only the old bits of the new defining subset must agree. -/
theorem hit_iff {Y A : Set β} {f : β → Set β} :
    κ ∈ answer Y f A ↔ κ ∈ Y ∧ trace κ A = trace κ (f κ) := by
  constructor
  · intro h
    exact ⟨h.1, Set.ext fun i => (h.2 i.val i.property).symm⟩
  · rintro ⟨hit, h⟩
    exact ⟨hit, fun i hi => (Set.ext_iff.mp h ⟨i, hi⟩).symm⟩

/-- The two conclusions of one successor rule. The cross-cutoff choice of A is
made here. The equation used for Z' only mentions the upper arguments. -/
theorem successor {b n : ℕ} {Y : Set (Iio κ)} (bad : ¬ Rounds (Blocks b) (n + 1) Y) :
    ∃ f : Iio κ → Set (Iio κ), ∀ (f' : β → Set β) (Y' A' Z' : Set β),
      trace κ Y' = Y → restrictList κ f' = f → κ ∈ Y' →
      trace κ A' = trace κ (f' κ) → Z' = answer Y' f' A' →
      trace κ Z' = answer Y f (trace κ (f' κ)) ∧
      Coherent f (trace κ Z') ∧ ¬ Rounds (Blocks b) n (trace κ Z') ∧ κ ∈ Z' := by
  obtain ⟨f, fail⟩ := fail_succ.mp bad
  refine ⟨f, ?_⟩
  rintro f' Y' A' _ hY hf hit agree rfl
  have e : trace κ (answer Y' f' A') = answer Y f (trace κ (f' κ)) := by
    rw [trace_answer, hY, hf, agree]
  rw [e]
  exact ⟨rfl, coherent_answer _ _ _, fail _, hit_iff.mpr ⟨hit, agree⟩⟩

variable [Nonempty (Iio κ)] [NoMaxOrder (Iio κ)]

/-- The old points of a copied cofinal set have supremum κ. -/
theorem cutoff_mem {C : Set (Iio κ)} {C' : Set β} (club : IsClub C')
    (cof : IsCofinal C) (agree : trace κ C' = C) : κ ∈ C' := by
  subst C
  apply club.isLUB_mem (t := Subtype.val '' trace κ C') (image_preimage_subset _ _)
    (cof.nonempty.image Subtype.val)
  constructor
  · rintro _ ⟨i, _, rfl⟩
    exact le_of_lt i.property
  · intro x hx
    by_contra! h
    obtain ⟨i, hi⟩ := exists_gt (⟨x, h⟩ : Iio κ)
    obtain ⟨j, hj, hij⟩ := cof i
    exact (hi.trans_le hij).not_ge (hx ⟨j, hj, rfl⟩)

/-- Terminal contradiction. A copied disjoint club would have to contain the hit. -/
theorem terminal {Y : Set (Iio κ)} (bad : ¬ Rounds (Blocks 0) 0 Y) :
    ∃ C, IsClub C ∧ Disjoint Y C ∧
      ∀ C' Y' : Set β, IsClub C' → trace κ C' = C → κ ∈ Y' → ¬ Disjoint Y' C' := by
  obtain ⟨C,hC,avoid⟩ := not_isStationary_iff.mp bad
  exact ⟨C,hC,avoid, fun _ _ club e hit dis =>
    disjoint_left.mp dis hit (cutoff_mem club hC.isCofinal e)⟩

end Copy
end Cardinals.Triples.ListStep

/-!
## Locality and Separation inside a possibly ill-founded membership structure

Here V and W stand for the two constructible segments of the proof. An upper
list can be an arbitrary external predicate on W. Only one bounded restriction
needs to be represented by an actual element of W.
-/
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Locality

variable {V W : Type*} [SetStructure V] [SetStructure W]
  [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Only ordinal pairs occur in the code. Empty rows have no entries. -/
def Entries (F : W → W → Prop) (t R : W) : Prop :=
  ∀ b i, ⟨b,i⟩ₖ ∈ R ↔ b ∈ t ∧ i ∈ b ∧ F b i

/-- For each allowed bound, the part of the relation strictly below that bound
is coded in the designated segment. -/
def Local (bounds old : W → Prop) (F : W → W → Prop) : Prop :=
  ∀ t, bounds t → ∃ R, old R ∧ Entries F t R

/-- In a transitive elementary substructure the powerset of any old square
already contains every W-subset of the square. -/
theorem old_square {j : V → W} (hj : Elementary j)
    (trans : ∀ x : V, ∀ y ∈ j x, y ∈ Set.range j)
    {t R : W} (ht : t ∈ Set.range j) (sub : R ⊆ t ×ˢ t) : R ∈ Set.range j := by
  obtain ⟨x,rfl⟩ := ht
  have pr : j (x ×ˢ x) = j x ×ˢ j x := by
    simpa [Function.comp_def] using hj prod.dfn ![x ×ˢ x, x, x]
  have pw : j (℘ (x ×ˢ x)) = ℘ (j (x ×ˢ x)) := by
    simpa [Function.comp_def] using hj power.dfn ![℘ (x ×ˢ x), x ×ˢ x]
  exact trans _ R (by rw [pw, pr, mem_power_iff]; exact sub)

/-- The lower Local assertion for a list in W. No rank function on external
sets and no Replacement in the surrounding structure are needed. -/
theorem lower {j : V → W} (hj : Elementary j)
    (trans : ∀ x : V, ∀ y ∈ j x, y ∈ Set.range j)
    {κ : W} [IsOrdinal κ] (old : ∀ t ∈ κ, t ∈ Set.range j) (f : W) :
    Local (· ∈ κ) (· ∈ Set.range j) (fun b i => ⟨b,i⟩ₖ ∈ f) := by
  intro t ht
  have ord := IsOrdinal.of_mem ht
  obtain ⟨R,hR⟩ := separation_exists (t ×ˢ t)
    (fun z => ∃ b i, z = ⟨b,i⟩ₖ ∧ i ∈ b ∧ z ∈ f) (by definability)
  refine ⟨R, old_square hj trans (old t ht) (fun z hz => ((hR z).mp hz).1), ?_⟩
  intro b i
  rw [hR, kpair_mem_iff]
  constructor
  · rintro ⟨⟨hb, _⟩, b', i', eq, hi, v⟩
    obtain ⟨rfl,rfl⟩ := kpair_inj eq
    exact ⟨hb,hi,v⟩
  · rintro ⟨hb,hi,v⟩
    exact ⟨⟨hb, ord.transitive b hb i hi⟩, b, i, rfl, hi, v⟩

/-- Local at the successor of κ recovers the desired row as an internal set.
There is no requirement that F itself be coded in W. -/
theorem criticalRow {bounds : W → Prop} {F : W → W → Prop} {κ : W}
    (loc : Local bounds (fun _ => True) F) (next : bounds (succ κ)) :
    ∃ A : W, A ⊆ κ ∧ ∀ i ∈ κ, i ∈ A ↔ F κ i := by
  obtain ⟨R, _, entries⟩ := loc (succ κ) next
  obtain ⟨A,hA⟩ := separation_exists κ (fun i => ⟨κ,i⟩ₖ ∈ R) (by definability)
  exact ⟨A, fun i hi => ((hA i).mp hi).1,
    fun i hi => by simp [hA, entries κ i, hi]⟩

/-- Equation (4) inside W, with only one cutoff. -/
def Update (Y f A Z : W) : Prop :=
  ∀ b, b ∈ Z ↔ b ∈ Y ∧ ∀ i ∈ b, ⟨b,i⟩ₖ ∈ f ↔ i ∈ A

def Homogeneous (f Z : W) : Prop :=
  ∀ a ∈ Z, ∀ b ∈ Z, a ∈ b → ∀ i ∈ a, ⟨a,i⟩ₖ ∈ f ↔ ⟨b,i⟩ₖ ∈ f

theorem step {bounds : W → Prop} {F : W → W → Prop} {κ Y : W}
    [IsOrdinal κ] (sub : Y ⊆ κ) (f : W) (loc : Local bounds (fun _ => True) F)
    (next : bounds (succ κ)) :
    ∃ A Z : W, (A ⊆ κ ∧ ∀ i ∈ κ, i ∈ A ↔ F κ i) ∧ Update Y f A Z ∧
      Z ⊆ Y ∧ Homogeneous f Z := by
  obtain ⟨A,small,hA⟩ := criticalRow loc next
  obtain ⟨Z,hZ⟩ := separation_exists Y
    (fun b => ∀ i ∈ b, ⟨b,i⟩ₖ ∈ f ↔ i ∈ A) (by definability)
  have sy : Z ⊆ Y := fun b hb => ((hZ b).mp hb).1
  refine ⟨A,Z,⟨small,hA⟩,hZ,sy,?_⟩
  intro a ha b hb hab i hi
  have ord := IsOrdinal.of_mem (sub b (sy b hb))
  exact (((hZ a).mp ha).2 i hi).trans
    (((hZ b).mp hb).2 i (ord.transitive a hab i hi)).symm

omit [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] in
/-- The upper update can be a relation on names. Only the case b=κ is used.
Agreement on the old bits of A suffices. -/
theorem keepHit {κ A : W} {F : W → W → Prop} {Y' A' Z' : W → Prop}
    (row : ∀ i ∈ κ, i ∈ A ↔ F κ i) (agree : ∀ i ∈ κ, A' i ↔ i ∈ A)
    (update : Z' κ ↔ Y' κ ∧ ∀ i ∈ κ, F κ i ↔ A' i) (hit : Y' κ) : Z' κ :=
  update.mpr ⟨hit, fun i hi => ((row i hi).symm.trans (agree i hi).symm)⟩

/-- A proper cutoff test. A code through κ alone loses a chosen bit at row κ. -/
theorem cutoff_not_enough {κ i : W} (hi : i ∈ κ) :
    ∃ F G : W → W → Prop, (∃ R, Entries F κ R ∧ Entries G κ R) ∧
      F κ i ∧ ¬ G κ i := by
  refine ⟨fun b j => b = κ ∧ j = i ∧ j ∈ b, fun _ _ => False,
    ⟨∅, ?_, ?_⟩, ⟨rfl, rfl, hi⟩, id⟩
  · intro b j
    by_cases e : b = κ
    · simp [e]
    · simp [e]
  · intro b j
    simp

omit [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] in
/-- Only cofinality below κ and the copied closure instance at κ enter the last rule. -/
theorem clubEnd {κ C : W} {Y' C' : W → Prop}
    (cof : ∀ i ∈ κ, ∃ j ∈ κ, i ∈ j ∧ j ∈ C)
    (agree : ∀ i ∈ κ, C' i ↔ i ∈ C)
    (closed : (∀ i ∈ κ, ∃ j ∈ κ, i ∈ j ∧ C' j) → C' κ)
    (hit : Y' κ) (avoid : ∀ i, Y' i → ¬ C' i) : False := by
  apply avoid κ hit
  apply closed
  intro i hi
  obtain ⟨j, hj, h, c⟩ := cof i hi
  exact ⟨j, hj, h, (agree j hj).mpr c⟩

/-- These two formulas can occur in single-cutoff comparisons. -/
def updateDef : SetTheorySemisentence 4 :=
  f“Y f A Z. ∀ b, b ∈ Z ↔ b ∈ Y ∧ ∀ i ∈ b, !kpair.dfn b i ∈ f ↔ i ∈ A”

def homogeneousDef : SetTheorySemisentence 2 :=
  f“f Z. ∀ a ∈ Z, ∀ b ∈ Z, a ∈ b → ∀ i ∈ a, !kpair.dfn a i ∈ f ↔ !kpair.dfn b i ∈ f”

instance update_defined : ℒₛₑₜ-relation₄[W] Update via updateDef :=
  ⟨fun _ => by simp [updateDef, Update]⟩

instance homogeneous_defined : ℒₛₑₜ-relation[W] Homogeneous via homogeneousDef :=
  ⟨fun _ => by simp [homogeneousDef, Homogeneous]⟩

/-- Given an actual bounded relation R in the model, construct the answer and the
subset defining it. R can have arbitrary entries away from its critical row. -/
def stepSentence : SetTheorySentence :=
  f“∀ k Y f R, !IsOrdinal.dfn k → Y ⊆ k →
      ∃ A Z, (A ⊆ k ∧ ∀ i ∈ k, i ∈ A ↔ !kpair.dfn k i ∈ R) ∧
        !updateDef Y f A Z ∧ Z ⊆ Y ∧ !homogeneousDef f Z”

theorem step_in_Z : 𝗭 ⊢ stepSentence := by
  apply SetTheory.complete.{0}
  intro U _ _ _
  simp [stepSentence]
  intro k Y f R ord sub
  let F := fun b i : U => ⟨b,i⟩ₖ ∈ R
  have loc : Local (· = succ k) (fun _ => True) F := by
    rintro _ rfl
    obtain ⟨q,hq⟩ := separation_exists R
      (fun z => ∃ b ∈ succ k, ∃ i ∈ b, z = ⟨b,i⟩ₖ) (by definability)
    refine ⟨q, trivial, ?_⟩
    intro b i
    rw [hq]
    constructor
    · rintro ⟨v, b', hb, i', hi, e⟩
      obtain ⟨rfl,rfl⟩ := kpair_inj e
      exact ⟨hb,hi,v⟩
    · rintro ⟨hb,hi,v⟩
      exact ⟨v,b,hb,i,hi,rfl⟩
  obtain ⟨A,Z,hA,u,s,c⟩ := step sub f loc rfl
  exact ⟨A,hA,Z,u,s,c⟩

/-- A fixed formula P can include both inaccessibility and the positivity test.
Its second slot is an internal number, so all bounds here allow nonstandard r. -/
def unbounded (P : SetTheorySemisentence 2) : SetTheorySemisentence 1 :=
  “r. ∀ a, !IsOrdinal.dfn a → ∃ d, a ∈ d ∧ !IsOrdinal.dfn d ∧ !P d r”

private theorem eval_pair {X : Type*} [SetStructure X] (P : SetTheorySemisentence 2)
    (v : Fin 2 → X) :
    (X ⊧/v P) ↔ (X ⊧/![v 0,v 1] P) := by rw [← Matrix.fun_eq_vec_two]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭] in
/-- Each old parameter can be used in the unboundedness conclusion, even if
it is a nonstandard natural of the smaller structure. -/
theorem reflect_param {j : V → W} (hj : Elementary j)
    {κ : W} (ord : IsOrdinal κ) (below : ∀ a : V, IsOrdinal a → j a ∈ κ)
    (P : SetTheorySemisentence 2) (r : V) (test : W ⊧/![κ, j r] P) :
    V ⊧/![r] (unbounded P) := by
  simp [unbounded]
  intro a ha
  have reflection := hj “a r. ∃ d, a ∈ d ∧ !IsOrdinal.dfn d ∧ !P d r” ![a, r]
  simp [Function.comp_def] at reflection
  obtain ⟨d, hd, od, pd⟩ := reflection.mpr
    ⟨κ, below a ha, ord, (eval_pair P _).mpr test⟩
  exact ⟨d, hd, od, (eval_pair P _).mp pd⟩

/-- All positive indices at most a given internal bound. -/
def boundedScheme (P : SetTheorySemisentence 2) : SetTheorySemisentence 1 :=
  “B. ∀ r, ¬!isEmpty r → (r ∈ B ∨ r = B) → !(unbounded P) r”

/-- Apply the proper-class argument to a bound fixed by a proof code.
An instance of the hypothesis uses a single parameter at a single cutoff. -/
theorem reflect_bounded {j : V → W} (hj : Elementary j)
    {κ : W} (ord : IsOrdinal κ) (below : ∀ a : V, IsOrdinal a → j a ∈ κ)
    (P : SetTheorySemisentence 2) (B : V)
    (test : ∀ r : W, r ≠ ∅ → (r ∈ j B ∨ r = j B) → W ⊧/![κ, r] P) :
    V ⊧/![B] (boundedScheme P) := by
  simp [boundedScheme]
  intro r positive bound
  have nz : j r ≠ ∅ := by
    intro eq
    obtain ⟨x,hx⟩ := positive.nonempty
    rw [hj.injective (eq.trans hj.empty.symm)] at hx
    simp at hx
  have small := bound.imp (hj.mem_iff _ _).mp (congrArg j)
  exact reflect_param hj ord below P r (test (j r) nz small)

end Cardinals.Triples.Locality
