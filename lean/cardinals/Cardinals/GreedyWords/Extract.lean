module

public import Cardinals.GreedyWords.Principle
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Option

@[expose] public section

namespace Cardinals.GreedyWords
open Finset

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {d m n : ℕ}
    {P : Test d} {T R : Table α} {B : Layout α m} {s t : Scan (Word α d)}
    {X : Stages α} {b : Peaks α m} {A : Rows α m} {D : Set (Word α d)}

omit [LinearOrder α] [WellFoundedLT α] in
theorem prev_sub {i : ℕ} (hi : i ≤ n)
    (nested : ∀ {i j}, i ≤ j → j ≤ n → X i ⊆ X j) : prev X i ⊆ X n := by
  unfold prev
  split
  · exact empty_subset _
  · exact nested (by omega) le_rfl

/-- The new row only needs to agree on the reduced domain. Prove that both
words are final-stage words before transporting the greedy decisions. -/
theorem Jump.transfer {a p q : α} {c : Fin m} {S U : α → Prop} {Z V Z' V' : Finset α}
    (h : Jump B T s a p q c S Z V)
    (sub : ∀ x, U x → S x) (params : Z' ⊆ Z) (hp : U p) (hq : U q)
    (dom : ∀ x, U x → x ∈ V') (par : Z' ⊆ V')
    (act : ∀ x, U x → ∃ y ∈ V', T a x = some y ∧ R a x = some y)
    (keep : ∀ w, Over V' w → (t.kept w ↔ s.kept w)) :
    Jump B R t a p q c U Z' V' := by
  have eq : ∀ x, U x → R a x = T a x := by
    intro x hx
    obtain ⟨_, _, e, f⟩ := act x hx
    exact f.trans e.symm
  constructor
  · intro x hx
    obtain ⟨y, hy, _, f⟩ := act x hx
    exact ⟨y, hy, f⟩
  · intro x hx l
    rw [eq x hx, h.fixes x (sub x hx) l]
  · rw [eq p hp, eq q hq]
    exact h.past
  · intro w v move
    have old : Moves T a S Z w v := by
      intro k
      rcases move k with ⟨hx, e⟩ | ⟨k0, hz, e⟩
      · exact Or.inl ⟨sub _ hx, (eq _ hx).symm.trans e⟩
      · exact Or.inr ⟨k0, params hz, e⟩
    have hw : Over V' w := by
      intro k
      rcases move k with h' | h'
      · exact dom _ h'.1
      · exact par h'.2.1
    have hv : Over V' v := by
      intro k
      rcases move k with ⟨hx, e⟩ | ⟨_, hz, e⟩
      · obtain ⟨y, hy, _, f⟩ := act _ hx
        exact Option.some.inj (f.symm.trans e) ▸ hy
      · rw [e]
        exact par hz
    exact (keep w hw).trans ((h.preserves w v old).trans (keep v hv).symm)

/-- The full finite power, with the lexicographic word type. -/
noncomputable def power (d : ℕ) (F : Finset α) : Finset (Word α d) :=
  (Fintype.piFinset fun _ : Fin d => F).image toLex

omit [WellFoundedLT α] in
@[simp] theorem mem_power {F : Finset α} {w : Word α d} :
    w ∈ power d F ↔ Over F w := by
  rw [power, mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact Fintype.mem_piFinset.mp hf
  · intro h
    exact ⟨ofLex w, Fintype.mem_piFinset.mpr h, rfl⟩

omit [WellFoundedLT α] in
theorem card_power (F : Finset α) :
    (power d F).card ≤ F.card ^ d :=
  card_image_le.trans (Fintype.card_piFinset_const F d).le

noncomputable def saved (s : Scan (Word α d)) (F : Finset α) :=
  power d F ∪ (power d F).image s.rep

theorem saved_eq (s : Scan (Word α d)) (F : Finset α) :
    (↑(saved s F) : Set (Word α d)) = s.shrink {w | Over F w} := by
  ext w
  simp [saved, Scan.shrink]

noncomputable def letters (P : Test d) (T : Table α) (F : Finset α)
    (E : Finset (Word α d)) :=
  F ∪ eraseNone ((univ ×ˢ E).image fun z : Pos d × Word α d => P.read T z.2 z.1)

omit [WellFoundedLT α] in
theorem letters_cover (F : Finset α) (E : Finset (Word α d)) :
    ∀ w ∈ E, P.Covered T (letters P T F E : Set α) w := by
  intro w hw i x e
  exact mem_union_right _ (mem_eraseNone.mpr
    (mem_image.mpr ⟨(i,w), mem_product.mpr ⟨mem_univ _, hw⟩, e⟩))

theorem letters_bound (P : Test d) (T : Table α) (F : Finset α) (s : Scan (Word α d)) :
    (letters P T F (saved s F)).card ≤ F.card + 2 * (d+1) * F.card ^ d := by
  have e : (saved s F).card ≤ F.card ^ d + F.card ^ d :=
    (card_union_le _ _).trans (Nat.add_le_add (card_power _) (card_image_le.trans (card_power _)))
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine (card_eraseNone_le _).trans (card_image_le.trans ?_)
  rw [card_product, card_univ, Fintype.card_option, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ e).trans ?_
  rw [← Nat.two_mul, ← Nat.mul_assoc, Nat.mul_comm (d+1) 2]

theorem Run.ends (h : Run B T s n X b A) {i j : ℕ} (ij : i < j) (jn : j < n)
    (c : Fin m) :
    (b i c ∈ X (n-1) ∧ b i c ≤ b j c) ∧ (b j c ∈ X (n-1) ∧ b j c ≤ b j c) :=
  ⟨⟨h.nested (by omega : i ≤ n-1) (by omega) (h.peak i (by omega) c).1,
      (h.rise i j ij jn.le c).le⟩,
    h.nested (by omega : j ≤ n-1) (by omega) (h.peak j jn.le c).1, le_rfl⟩

/-- The ambient order, table and dictionary can all be infinite. -/
theorem Run.extract (h : Run B T (P.scan T D) n X b A) :
    let E := saved (P.scan T D) (X n)
    let L := letters P T (X n) E
    Witness P n L B (cut T L) E X b A ∧
      L.card ≤ (X n).card + 2 * (d+1) * (X n).card ^ d := by
  let s := P.scan T D
  let E := saved s (X n)
  let L := letters P T (X n) E
  let t := P.scan (cut T L) E
  have incl : X n ⊆ L := subset_union_left
  have cover : ∀ w ∈ (↑E : Set (Word α d)), P.Covered T L w :=
    letters_cover (X n) E
  have sub : {w | Over (X n) w} ⊆ D := fun w hw => h.full w hw
  have agree : ∀ w ∈ (↑E : Set (Word α d)), (t.kept w ↔ s.kept w) ∧ t.rep w = s.rep w := by
    unfold t E at *
    rw [saved_eq] at cover ⊢
    exact P.restrict T sub cover
  have full : ∀ w, Over (X n) w → w ∈ (↑E : Set (Word α d)) :=
    fun _ hw => mem_union_left _ (mem_power.mpr hw)
  refine ⟨⟨?_, incl, fun _ _ _ e => (cut_some.mp e).2,
    fun w hw i => cover w hw (some i) _ rfl, E.finite_toSet⟩, letters_bound P T (X n) s⟩
  refine ⟨h.laws.cut _, full, h.nested, h.start, h.peak, h.rise, ?_, ?_, h.name, ?_⟩
  · intro i hi x hx y hy z e
    exact h.prod i hi x hx y hy z (cut_some.mp e).1
  · intro i hi w hw
    change Over _ (t.rep w)
    rw [(agree w (full w (hw.mono (h.nested hi.le le_rfl)))).2]
    exact h.reps i hi w hw
  · intro c i j ij jn
    have jump := h.jump c i j ij jn
    obtain ⟨p, q⟩ := h.ends ij jn c
    refine jump.transfer (fun _ hx => hx) (fun _ hx => hx) p q
      (fun _ hx => h.nested (Nat.sub_le n 1) le_rfl hx.1) (prev_sub (by omega) h.nested)
      ?_ (fun w hw => (agree w (full w hw)).1)
    intro x hx
    obtain ⟨y, hy, e⟩ := jump.total x hx
    exact ⟨y, hy, e, cut_some.mpr ⟨e,
      incl (h.nested jn le_rfl (h.name c i j ij jn)),
      incl (h.nested (Nat.sub_le n 1) le_rfl hx.1), incl hy⟩⟩

end Cardinals.GreedyWords
