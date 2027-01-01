module
public import ReplaySteel.Columns

@[expose] public section

/-! Little-endian binary numerals on the model's own omega. -/
open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal.Numerals
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {m : ℕ} {x y i j n : V}

def half (x : V) : V := sUnion (sep omega fun y => x = dbl y ∨ x = succ (dbl y))

@[defn] theorem dtHalf {x : (Fin m → V) → V} (hx : DT x) :
    DT fun c => half (x c) := by unfold half; prove_def

theorem half_eq (hy : y ∈ (omega : V)) (e : x = dbl y ∨ x = succ (dbl y)) :
    half x = y := by
  apply SetModel.ext
  intro j
  rw [half,mem_sUnion]
  constructor
  · rintro ⟨z,hz,hj⟩
    rw [mem_sep] at hz
    have eq : z = y := by
      rcases hz with ⟨h,r|r⟩ <;> rcases e with t|t
      · exact dbl_inj h hy (r.symm.trans t)
      · exact (dbl_ne h hy (r.symm.trans t)).elim
      · exact (dbl_ne hy h (t.symm.trans r)).elim
      · exact dbl_inj h hy (succ_inj (r.symm.trans t))
    exact eq ▸ hj
  · exact fun h => ⟨y,by rw [mem_sep]; exact ⟨hy,e⟩,h⟩

theorem half_mem (hx : x ∈ (omega : V)) : half x ∈ (omega : V) := by
  obtain ⟨y,hy,e⟩ := dbl_cases hx
  rwa [half_eq hy e]

def shift (x i : V) : V := natRec x (fun _ r => half r) i

@[defn] theorem dtShift {x i : (Fin m → V) → V} (hx : DT x) (hi : DT i) :
    DT fun c => shift (x c) (i c) := by unfold shift; prove_def

theorem shift_zero (x : V) : shift x ∅ = x := natRec_empty (by prove_def)

theorem shift_step (x : V) (hi : i ∈ (omega : V)) :
    shift x (succ i) = half (shift x i) :=
  natRec_succ (H := fun _ r => half r) (by prove_def) hi

theorem shift_succ (x : V) (hi : i ∈ (omega : V)) :
    shift x (succ i) = shift (half x) i := by
  refine omega_induction (P := fun i => shift x (succ i) = shift (half x) i)
    (by prove_def) ?_ ?_ hi
  · rw [shift_step x empty_mem_omega,shift_zero,shift_zero]
  intro j hj ih
  rw [shift_step x (succ_mem_omega hj),ih,shift_step _ hj]

def Bit (x i : V) : Prop := shift x i ∉ (evs : V)

@[defn] theorem dpBit {x i : (Fin m → V) → V} (hx : DT x) (hi : DT i) :
    DP fun c => Bit (x c) (i c) := by unfold Bit; prove_def

theorem bit_zero (x : V) : Bit x ∅ ↔ x ∉ (evs : V) := by rw [Bit,shift_zero]

theorem bit_succ (x : V) (hi : i ∈ (omega : V)) : Bit x (succ i) ↔ Bit (half x) i := by
  rw [Bit,shift_succ x hi,Bit]

theorem zero_bit (hi : i ∈ (omega : V)) : ¬ Bit (∅ : V) i := by
  refine omega_induction (P := fun j => ¬ Bit (∅ : V) j) (by prove_def) ?_ ?_ hi
  · rw [bit_zero]
    have h := dbl_mem_evs (empty_mem_omega (V := V))
    rw [dbl_empty] at h
    exact fun t => t h
  intro j hj ih
  rwa [bit_succ _ hj,half_eq empty_mem_omega (.inl dbl_empty.symm)]

/-- The support can be any internal subset of n. All higher digits vanish. -/
theorem encode (hn : n ∈ (omega : V)) :
    ∀ w : V, w ∈ power n → ∃ x, x ∈ (omega : V) ∧
      ∀ i, i ∈ (omega : V) → (Bit x i ↔ i ∈ w) := by
  refine omega_induction (P := fun n => ∀ w : V, w ∈ power n → ∃ x, x ∈ (omega : V) ∧
    ∀ i, i ∈ (omega : V) → (Bit x i ↔ i ∈ w)) (by prove_def) ?_ ?_ hn
  · intro w hw
    exact ⟨∅,empty_mem_omega,fun i hi => iff_of_false (zero_bit hi)
      (fun h => notMem_empty _ (mem_power.1 hw i h))⟩
  intro k hk ih w hw
  obtain ⟨y,hy,h⟩ := ih (sep k fun j => succ j ∈ w)
    (mem_power.2 fun j hj => by rw [mem_sep] at hj; exact hj.1)
  have build (x : V) (e : half x = y) (b : Bit x ∅ ↔ ∅ ∈ w) :
      ∀ i, i ∈ (omega : V) → (Bit x i ↔ i ∈ w) := by
    intro i hi
    rcases omega_cases hi with rfl | ⟨j,hj,rfl⟩
    · exact b
    rw [bit_succ x hj,e,h j hj,mem_sep]
    refine and_iff_right_of_imp fun m => ?_
    have sub := ((isOrd_of_mem_omega hj).succ.mem_succ_iff (isOrd_of_mem_omega hk)).1
      (mem_power.1 hw _ m)
    exact sub _ (mem_succ.2 (.inr rfl))
  by_cases b : (∅ : V) ∈ w
  · exact ⟨_,succ_mem_omega (dbl_mem hy),build _
      (half_eq hy (.inr rfl)) (iff_of_true ((bit_zero _).2 (succ_dbl_notMem_evs hy)) b)⟩
  exact ⟨_,dbl_mem hy,build _ (half_eq hy (.inl rfl))
    (iff_of_false (fun h => (bit_zero _).1 h (dbl_mem_evs hy)) b)⟩

def word (n x : V) : V := sep n (Bit x)

@[defn] theorem dtWord {n x : (Fin m → V) → V} (hn : DT n) (hx : DT x) :
    DT fun c => word (n c) (x c) := by unfold word; prove_def

theorem word_mem (n x : V) : word n x ∈ power n :=
  mem_power.2 fun _ h => by rw [word,mem_sep] at h; exact h.1

theorem onto (hn : n ∈ (omega : V)) {w : V} (hw : w ∈ power n) :
    ∃ x, x ∈ (omega : V) ∧ word n x = w := by
  obtain ⟨x,hx,h⟩ := encode hn _ hw
  refine ⟨x,hx,SetModel.ext fun j => ?_⟩
  rw [word,mem_sep]
  exact ⟨fun t => (h j (mem_omega_subset hn _ t.1)).1 t.2,fun t =>
    ⟨mem_power.1 hw _ t,(h j (mem_omega_subset hn _ (mem_power.1 hw _ t))).2 t⟩⟩

theorem lift_half (hx : x ∈ (omega : V)) (h : i ∈ half x) : succ i ∈ x := by
  obtain ⟨y,hy,e⟩ := dbl_cases hx
  rw [half_eq hy e] at h
  have hi := mem_omega_subset hy _ h
  have sub : succ i ⊆ succ (dbl i) := by
    intro z hz
    rcases mem_succ.1 hz with hz|rfl
    · exact mem_succ.2 (.inl (subset_dbl hi _ hz))
    exact ((isOrd_of_mem_omega hi).mem_succ_iff (isOrd_of_mem_omega (dbl_mem hi))).2
      (subset_dbl hi)
  have a := ((isOrd_of_mem_omega hi).succ.mem_or_subset (isOrd_of_mem_omega (dbl_mem hy)))
  have t : succ i ∈ dbl y := by
    rcases a with a|a
    · exact a
    exact (mem_irrefl _ (sub _ (a _ (dbl_lt hy _ h)))).elim
  rcases e with rfl|rfl
  · exact t
  exact mem_succ.2 (.inl t)

theorem bit_lt (hi : i ∈ (omega : V)) :
    ∀ x, x ∈ (omega : V) → Bit x i → i ∈ x := by
  refine omega_induction (P := fun i => ∀ x, x ∈ (omega : V) → Bit x i → i ∈ x)
    (by prove_def) ?_ ?_ hi
  · intro x hx b
    rcases omega_cases hx with rfl|⟨k,hk,rfl⟩
    · exact (zero_bit empty_mem_omega b).elim
    exact isOrd_empty.mem_succ_iff (isOrd_of_mem_omega hk) |>.2 (fun z hz => (notMem_empty z hz).elim)
  intro j hj ih x hx b
  exact lift_half hx (ih _ (half_mem hx) ((bit_succ _ hj).1 b))

theorem bit_ext_bounded (hn : n ∈ (omega : V)) :
    ∀ x y : V, x ∈ n → y ∈ n →
      (∀ j, j ∈ (omega : V) → (Bit x j ↔ Bit y j)) → x = y := by
  refine omega_induction (P := fun n => ∀ x y : V, x ∈ n → y ∈ n →
    (∀ j, j ∈ (omega : V) → (Bit x j ↔ Bit y j)) → x = y) (by prove_def)
    (fun x _ hx => (notMem_empty x hx).elim) ?_ hn
  intro k hk ih x y hx hy h
  rcases omega_cases hk with rfl|⟨l,hl,rfl⟩
  · exact ((mem_succ.1 hx).resolve_left (notMem_empty _)).trans
      ((mem_succ.1 hy).resolve_left (notMem_empty _)).symm
  have smaller (z : V) (hz : z ∈ succ (succ l)) : half z ∈ succ l := by
    have oz := mem_omega_subset (succ_mem_omega hk) _ hz
    rcases omega_cases (half_mem oz) with e|⟨i,hi,e⟩
    · rw [e]
      exact isOrd_empty.mem_succ_iff (isOrd_of_mem_omega hl) |>.2 (fun z hz => (notMem_empty z hz).elim)
    have q : succ i ∈ z := lift_half oz (by rw [e]; exact mem_succ.2 (.inr rfl))
    rw [e]
    exact ((isOrd_of_mem_omega oz).mem_succ_iff (isOrd_of_mem_omega hk)).1 hz _ q
  have eq := ih _ _ (smaller x hx) (smaller y hy) (fun j hj =>
    (bit_succ _ hj).symm.trans ((h _ (succ_mem_omega hj)).trans (bit_succ _ hj)))
  have par := h _ empty_mem_omega
  rw [bit_zero,bit_zero] at par
  obtain ⟨a,ha,ea⟩ := dbl_cases (mem_omega_subset (succ_mem_omega hk) _ hx)
  obtain ⟨b,hb,eb⟩ := dbl_cases (mem_omega_subset (succ_mem_omega hk) _ hy)
  rw [half_eq ha ea,half_eq hb eb] at eq
  subst b
  rcases ea with rfl|rfl <;> rcases eb with rfl|rfl
  · rfl
  · exact (par.mpr (succ_dbl_notMem_evs ha) (dbl_mem_evs ha)).elim
  · exact (par.mp (succ_dbl_notMem_evs ha) (dbl_mem_evs ha)).elim
  · rfl

theorem bit_ext (hx : x ∈ (omega : V)) (hy : y ∈ (omega : V))
    (h : ∀ j, j ∈ (omega : V) → (Bit x j ↔ Bit y j)) : x = y := by
  rcases (isOrd_of_mem_omega hx).mem_or_subset (isOrd_of_mem_omega hy) with lt|sub
  · exact bit_ext_bounded (succ_mem_omega hy) _ _ (mem_succ.2 (.inl lt))
      (mem_succ.2 (.inr rfl)) h
  exact bit_ext_bounded (succ_mem_omega hx) _ _ (mem_succ.2 (.inr rfl))
    (((isOrd_of_mem_omega hy).mem_succ_iff (isOrd_of_mem_omega hx)).2 sub) h

/-- Prefix key with a single delimiter at position n. -/
def key (n w : V) : V :=
  sUnion (sep omega fun x => ∀ j, j ∈ (omega : V) →
    (Bit x j ↔ j ∈ w ∨ j = n))

@[defn] theorem dtKey {n w : (Fin m → V) → V} (hn : DT n) (hw : DT w) :
    DT fun c => key (n c) (w c) := by unfold key; prove_def

theorem key_spec (hn : n ∈ (omega : V)) {w : V} (hw : w ∈ power n) :
    key n w ∈ (omega : V) ∧ ∀ j, j ∈ (omega : V) →
      (Bit (key n w) j ↔ j ∈ w ∨ j = n) := by
  obtain ⟨x,hx,h⟩ := encode (succ_mem_omega hn)
    (sep (succ n) fun j => j ∈ w ∨ j = n)
    (mem_power.2 fun j hj => by rw [mem_sep] at hj; exact hj.1)
  have spec (j : V) (hj : j ∈ (omega : V)) : Bit x j ↔ j ∈ w ∨ j = n := by
    rw [h j hj,mem_sep]
    exact ⟨And.right,fun t => ⟨mem_succ.2 (t.imp_left (mem_power.1 hw j)),t⟩⟩
  have e : key n w = x := by
    apply SetModel.ext
    intro j
    rw [key,mem_sUnion]
    constructor
    · rintro ⟨y,hy,hj⟩
      rw [mem_sep] at hy
      have eq := bit_ext hy.1 hx (fun i hi => (hy.2 i hi).trans (spec i hi).symm)
      exact eq ▸ hj
    exact fun hj => ⟨x,by rw [mem_sep]; exact ⟨hx,spec⟩,hj⟩
  rw [e]
  exact ⟨hx,spec⟩

end
end ReplaySteel.Internal.Numerals
