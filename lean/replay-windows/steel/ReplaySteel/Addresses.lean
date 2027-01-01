module
public import ReplaySteel.Sections
public import SetModel.Suslin.InfinitaryCodes

@[expose] public section

/-! Internal arithmetic for the specific address (a+b)²+a. -/
open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {m : ℕ} {a b c d x y : V}

theorem add_comm (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) : addN a b = addN b a := by
  refine omega_induction (P := fun j => addN a j = addN j a) (by prove_def) ?_ ?_ hb
  · rw [addN_zero,zero_addN ha]
  intro j _ ih
  rw [addN_succ,succ_addN ha,ih]

theorem add_mono_right (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V))
    (hc : c ∈ (omega : V)) (h : b ⊆ c) : addN a b ⊆ addN a c := by
  rcases ((isOrd_of_mem_omega hb).subset_iff (isOrd_of_mem_omega hc)).1 h with t|rfl
  · exact (isOrd_of_mem_omega (addN_mem ha hc)).1 _ (addN_mem_addN t)
  exact fun _ h => h

theorem add_mono (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V))
    (hc : c ∈ (omega : V)) (hd : d ∈ (omega : V)) (h : a ⊆ c) (g : b ⊆ d) :
    addN a b ⊆ addN c d := by
  have q : addN a b ⊆ addN c b := by
    rw [add_comm ha hb,add_comm hc hb]
    exact add_mono_right hb ha hc h
  exact fun _ t => add_mono_right hc hb hd g _ (q _ t)

def times (a b : V) : V := natRec ∅ (fun _ r => addN r a) b

@[defn] theorem dtTimes {a b : (Fin m → V) → V} (ha : DT a) (hb : DT b) :
    DT fun c => times (a c) (b c) := by unfold times; prove_def

theorem times_zero (a : V) : times a ∅ = ∅ := natRec_empty (by prove_def)

theorem times_succ (a : V) (hb : b ∈ (omega : V)) :
    times a (succ b) = addN (times a b) a :=
  natRec_succ (H := fun _ r => addN r a) (by prove_def) hb

theorem times_mem (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) :
    times a b ∈ (omega : V) := by
  refine omega_induction (P := fun j => times a j ∈ (omega : V)) (by prove_def) ?_ ?_ hb
  · rw [times_zero]; exact empty_mem_omega
  intro j hj ih
  rw [times_succ _ hj]
  exact addN_mem ih ha

theorem times_le (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V))
    (hc : c ∈ (omega : V)) (h : a ⊆ c) : times a b ⊆ times c b := by
  refine omega_induction (P := fun j => times a j ⊆ times c j) (by prove_def) ?_ ?_ hb
  · rw [times_zero,times_zero]; exact fun _ z => z
  intro j hj ih
  rw [times_succ _ hj,times_succ _ hj]
  exact add_mono (times_mem ha hj) ha (times_mem hc hj) hc ih h

theorem times_lt (_ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) :
    ∀ i, i ∈ b → addN (times a i) a ⊆ times a b := by
  refine omega_induction (P := fun j => ∀ i, i ∈ j → addN (times a i) a ⊆ times a j)
    (by prove_def) (fun _ h => (notMem_empty _ h).elim) ?_ hb
  intro j hj ih i hi
  rw [times_succ _ hj]
  rcases mem_succ.1 hi with hi|rfl
  · exact fun _ t => subset_addN _ _ _ (ih i hi _ t)
  exact fun _ t => t

def pair (a b : V) := addN (times (addN a b) (addN a b)) a

theorem pair_mem (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) :
    pair a b ∈ (omega : V) :=
  addN_mem (times_mem (addN_mem ha hb) (addN_mem ha hb)) ha

theorem pair_grows (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) : b ⊆ pair a b := by
  have hs := addN_mem ha hb
  have sub : b ⊆ addN a b := by rw [add_comm ha hb]; exact subset_addN _ _
  intro i hi
  apply subset_addN _ _ i
  rcases omega_cases hs with z|⟨k,hk,z⟩
  · exact (notMem_empty i (z ▸ sub i hi)).elim
  have pos : (∅ : V) ∈ addN a b := by
    rw [z]
    exact (isOrd_empty.mem_succ_iff (isOrd_of_mem_omega hk)).2 fun _ h => (notMem_empty _ h).elim
  apply times_lt hs hs _ pos i
  rw [times_zero,zero_addN hs]
  exact sub i hi

theorem pair_lt (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V))
    (hc : c ∈ (omega : V)) (hd : d ∈ (omega : V)) (lt : addN a b ∈ addN c d) :
    pair a b ∈ pair c d := by
  have hs := addN_mem ha hb
  have ht := addN_mem hc hd
  have le := (isOrd_of_mem_omega ht).1 _ lt
  have q := times_le hs hs ht le
  have small := add_mono_right (times_mem hs hs) ha hs (subset_addN a b)
  have z : addN (times (addN a b) (addN a b)) (addN a b) ∈
      addN (times (addN c d) (addN a b)) (addN c d) := by
    have t := add_mono (times_mem hs hs) hs (times_mem ht hs) hs q (fun _ h => h)
    have r := addN_mem_addN (l := times (addN c d) (addN a b)) lt
    rcases ((isOrd_of_mem_omega (addN_mem (times_mem hs hs) hs)).subset_iff
      (isOrd_of_mem_omega (addN_mem (times_mem ht hs) hs))).1 t with l|e
    · exact (isOrd_of_mem_omega (addN_mem (times_mem ht hs) ht)).trans l r
    rwa [e]
  apply subset_addN _ _
  apply times_lt ht ht _ lt
  rcases ((isOrd_of_mem_omega (pair_mem ha hb)).subset_iff
    (isOrd_of_mem_omega (addN_mem (times_mem hs hs) hs))).1 small with l|e
  · exact (isOrd_of_mem_omega (addN_mem (times_mem ht hs) ht)).trans l z
  exact e.symm ▸ z

def graph (V : Type u) [L.Structure V] [IsZFC V] : V :=
  lam (prod omega omega) fun p => pair (pfst p) (psnd p)

theorem addr_eq (ha : a ∈ (omega : V)) (hb : b ∈ (omega : V)) :
    addr (graph V) a b = pair a b := by
  rw [addr,graph,app_lam (opair_mem_prod.2 ⟨ha,hb⟩) (by unfold pair; prove_def),
    pfst_opair,psnd_opair]

theorem addresses : Addresses (graph V) where
  num _ _ ha hb := by rw [addr_eq ha hb]; exact pair_mem ha hb
  grows _ _ ha hb := by rw [addr_eq ha hb]; exact pair_grows ha hb
  left a b c d ha hb hc hd eq := by
    rw [addr_eq ha hb,addr_eq hc hd] at eq
    rcases (isOrd_of_mem_omega (addN_mem ha hb)).trichotomy
      (isOrd_of_mem_omega (addN_mem hc hd)) with lt|e|lt
    · exact (mem_irrefl _ (eq ▸ pair_lt ha hb hc hd lt)).elim
    · unfold pair at eq
      rw [e] at eq
      exact addN_inj (isOrd_of_mem_omega ha) (isOrd_of_mem_omega hc) eq
    exact (mem_irrefl _ (eq ▸ pair_lt hc hd ha hb lt)).elim

end
end ReplaySteel.Internal.Numerals
