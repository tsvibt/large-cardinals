module
public import Replay.WitnessTowers
public import Mathlib.Order.WellFounded

@[expose] public section

/-! An ordered product of one measure. The order of the quantifiers
can depend on the public data. Inserting a variable anywhere leaves
all old marginals intact. -/
set_option autoImplicit false
namespace Replay.Hom.Ordered
open ClosedGame Filter
noncomputable section
open scoped Classical

def encode : List ℕ → ℕ
  | [] => 0
  | i :: t => Nat.pair i (encode t) + 1

theorem injective : Function.Injective encode := by
  intro s
  induction s with
  | nil =>
    intro t
    cases t <;> simp [encode]
  | cons i s ih =>
    intro t h
    cases t with
    | nil => simp [encode] at h
    | cons j t =>
      change Nat.pair i (encode s) + 1 = Nat.pair j (encode t) + 1 at h
      have e := congrArg Nat.unpair (Nat.succ.inj h)
      simp only [Nat.unpair_pair,Prod.mk.injEq] at e
      rw [e.1,ih e.2]

def decode (i : ℕ) : List ℕ :=
  if h : ∃ v, encode v = i then Classical.choose h else []

theorem decode_encode (v : List ℕ) : decode (encode v) = v := by
  have h : ∃ w, encode w = encode v := ⟨v,rfl⟩
  rw [decode,dite_eq_left h]
  exact injective (Classical.choose_spec h)

structure Order where
  lt : ℕ → ℕ → Prop
  asym : ∀ {i j}, lt i j → ¬lt j i
  total : ∀ {i j}, i ≠ j → lt i j ∨ lt j i
  trans : ∀ {i j k}, lt i j → lt j k → lt i k

namespace Order
variable (r : Order)

def put (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | j :: l => if r.lt i j then i :: j :: l else j :: put i l

def run : ℕ → List ℕ
  | 0 => []
  | n+1 => r.put n (run n)

theorem mem_put (i k : ℕ) (l : List ℕ) :
    k ∈ r.put i l ↔ k = i ∨ k ∈ l := by
  induction l with
  | nil => simp [put]
  | cons j l ih =>
    rw [put]
    split
    · exact List.mem_cons
    simp only [List.mem_cons,ih]
    exact or_left_comm

theorem mem_run (k n : ℕ) : k ∈ r.run n ↔ k < n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run,mem_put,ih]
    omega

theorem put_sorted {i : ℕ} {l : List ℕ} (h : l.Pairwise r.lt) (new : i ∉ l) :
    (r.put i l).Pairwise r.lt := by
  induction l with
  | nil => simp [put]
  | cons j l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    simp only [List.mem_cons,not_or] at new
    rw [put]
    split
    next ij =>
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · exact ij
      exact r.trans ij (head k hk)
    next ij =>
      refine List.pairwise_cons.mpr ⟨?_,ih tail new.2⟩
      intro k hk
      rcases (r.mem_put i k l).mp hk with rfl|hk
      · exact (r.total new.1).resolve_left ij
      exact head k hk

theorem sorted (n : ℕ) : (r.run n).Pairwise r.lt := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact r.put_sorted ih (fun h => Nat.lt_irrefl n ((r.mem_run n n).mp h))

theorem run_eq (t : Order) (n : ℕ)
    (e : ∀ i j, i < n → j < n → (r.lt i j ↔ t.lt i j)) : r.run n = t.run n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have aux (l : List ℕ) (hl : ∀ j ∈ l, j < n) : r.put n l = t.put n l := by
      induction l with
      | nil => rfl
      | cons j l step =>
        have a := e n j (Nat.lt_succ_self n) (Nat.lt_succ_of_lt (hl j (by simp)))
        rw [put,put]
        by_cases h : r.lt n j
        · rw [ite_eq_left h,ite_eq_left (a.mp h)]
        rw [ite_eq_right h,ite_eq_right (mt a.mpr h),step (fun k hk => hl k (List.mem_cons_of_mem _ hk))]
    rw [run,run,ih (fun i j hi hj => e i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj))]
    exact aux _ (fun j hj => (t.mem_run j n).mp hj)

end Order

variable {I Y : Type} (s : Seed I Y)

def setAt (g : ℕ → Y) (i : ℕ) (b : Y) : ℕ → Y :=
  fun j => if j = i then b else g j

def draw : List ℕ → (ℕ → Y) → Ultrafilter (ℕ → Y)
  | [], g => pure g
  | i :: l, g => s.μ.bind fun b => draw l (setAt g i b)

def good (l : List ℕ) (g : ℕ → Y) (E : (ℕ → Y) → Prop) :=
  ∀ᶠ f in (draw s l g).toFilter, E f

theorem step (i : ℕ) (l : List ℕ) (g : ℕ → Y) (E : (ℕ → Y) → Prop) :
    good s (i :: l) g E ↔ ∀ᶠ b in s.μ.toFilter, good s l (setAt g i b) E := Iff.rfl

theorem complete {J : Type} (cc : Intersects J s.μ) (l : List ℕ) (g : ℕ → Y) :
    Intersects J (draw s l g) := by
  induction l generalizing g with
  | nil => exact fun _ he j => he j
  | cons i l ih =>
    intro E h
    exact (cc (fun j b => good s l (setAt g i b) (E j)) h).mono
      fun b hb => ih (setAt g i b) E hb

theorem agree (l : List ℕ) (g h : ℕ → Y) (E : (ℕ → Y) → Prop)
    (keep : ∀ f f' : ℕ → Y, (∀ j, g j = h j ∨ j ∈ l → f j = f' j) → (E f ↔ E f')) :
    good s l g E ↔ good s l h E := by
  induction l generalizing g h with
  | nil =>
    exact keep g h fun j hj => hj.resolve_right (List.not_mem_nil)
  | cons i l ih =>
    rw [step,step]
    apply eventually_congr
    refine Eventually.of_forall fun b => ih _ _ ?_
    intro f f' eq
    apply keep
    intro j hj
    apply eq
    by_cases e : j = i
    · exact Or.inl (by simp [setAt,e])
    simp only [List.mem_cons,e,false_or] at hj
    simpa only [setAt,ite_eq_right e] using hj

theorem ignore (r : Order) (i : ℕ) (l : List ℕ) (g : ℕ → Y) (E : (ℕ → Y) → Prop)
    (keep : ∀ f f' : ℕ → Y, (∀ j, j ≠ i → f j = f' j) → (E f ↔ E f')) :
    good s (r.put i l) g E ↔ good s l g E := by
  have first (t : List ℕ) (u : ℕ → Y) : good s (i :: t) u E ↔ good s t u E := by
    rw [step]
    have e (b : Y) : good s t (setAt u i b) E ↔ good s t u E := by
      apply agree
      intro f f' he
      exact keep f f' fun j hj => he j (Or.inl (ite_eq_right hj))
    exact ⟨fun h => let ⟨b,hb⟩ := h.exists; (e b).mp hb,
      fun h => Eventually.of_forall fun b => (e b).mpr h⟩
  induction l generalizing g with
  | nil => exact first [] g
  | cons j l ih =>
    rw [Order.put]
    split
    · exact first _ _
    rw [step,step]
    exact eventually_congr (Eventually.of_forall fun b => ih (setAt g j b))

def measures (r : Order) (b : Y) (n : ℕ) : Ultrafilter (List Y) :=
  (draw s (r.run (n+1)) (fun _ => b)).map fun f => past f (n+1)

theorem past_eq {f g : ℕ → Y} {n : ℕ} (e : ∀ j, j < n → f j = g j) :
    past f n = past g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [snoc,snoc g,ih (fun j hj => e j (Nat.lt_succ_of_lt hj)),e n (Nat.lt_succ_self n)]

theorem laws (r : Order) (b : Y) : TowerLaws I (measures s r b) := by
  have cc {J : Type} (c : Intersects J s.μ) (n : ℕ) :
      Intersects J (measures s r b n) :=
    fun E h => complete s c _ (fun _ => b) (fun j f => E j (past f (n+1))) h
  refine ⟨fun n => ?_,cc s.countable,cc s.complete,?_⟩
  · change good s (r.run (n+1)) (fun _ => b) (fun f => (past f (n+1)).length = n+1)
    exact Eventually.of_forall fun f => past_length f (n+1)
  intro i n le E
  have h : good s (r.run (i+1)) (fun _ => b) (fun f => E (past f (i+1))) ↔
      good s (r.run (n+1)) (fun _ => b) (fun f => E (past f (i+1))) := by
    induction n, le using Nat.le_induction with
    | base => rfl
    | succ n le ih =>
      apply ih.trans
      symm
      apply ignore s r (n+1) (r.run (n+1))
      intro f g eq
      rw [past_eq (fun j (hj : j < i+1) => eq j (by omega))]
  change _ ↔ good s (r.run (n+1)) (fun _ => b) (fun f => E ((past f (n+1)).take (i+1)))
  simp only [past_take _ (Nat.succ_le_succ le)]
  exact h

end
end Replay.Hom.Ordered
