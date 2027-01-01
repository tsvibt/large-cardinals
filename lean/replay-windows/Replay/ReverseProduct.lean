module
public import Replay.TowerTree
public import Mathlib.Data.Nat.Init

@[expose] public section

/-! A closed test can be made into a total tower. Each new coordinate
is sampled OUTSIDE the old product. After a finite rejection, this
forces a strictly descending tail in any simultaneous lift. -/
set_option autoImplicit false
namespace Replay.Hom
open Filter ClosedGame
noncomputable section

variable {Y I : Type}

structure Seed (I Y : Type) where
  μ : Ultrafilter Y
  countable : Intersects ℕ μ
  complete : Intersects I μ
  rel : Y → Y → Prop
  wf : WellFounded rel
  tails : ∀ᶠ b in μ.toFilter, ∀ᶠ a in μ.toFilter, rel b a

namespace Reverse

def product (q : ℕ → Ultrafilter Y) : ℕ → Ultrafilter (List Y)
  | 0 => pure []
  | n+1 => (q n).bind fun b => (product q n).map (fun w => w ++ [b])

variable (q : ℕ → Ultrafilter Y)

theorem at_zero (E : List Y → Prop) :
    (∀ᶠ w in (product q 0).toFilter, E w) ↔ E [] := Iff.rfl

theorem at_step (n : ℕ) (E : List Y → Prop) :
    (∀ᶠ w in (product q (n+1)).toFilter, E w) ↔
      ∀ᶠ b in (q n).toFilter, ∀ᶠ w in (product q n).toFilter, E (w ++ [b]) := Iff.rfl

theorem length (n : ℕ) : ∀ᶠ w in (product q n).toFilter, w.length = n := by
  induction n with
  | zero => exact (at_zero q _).mpr rfl
  | succ n ih =>
    rw [at_step]
    exact Eventually.of_forall fun b => ih.mono fun w hw => by simp [hw]

theorem complete (h : ∀ i, Intersects I (q i)) (n : ℕ) : Intersects I (product q n) := by
  induction n with
  | zero => exact fun _ he i => he i
  | succ n ih =>
    intro E he
    rw [at_step]
    have hh := h n (fun i b => ∀ᶠ w in (product q n).toFilter, E i (w ++ [b]))
      (fun i => (at_step q n _).mp (he i))
    exact hh.mono fun b hb => ih (fun i w => E i (w ++ [b])) hb

private theorem take_before {i : ℕ} {w : List Y} (b : Y) (h : i ≤ w.length) :
    (w ++ [b]).take i = w.take i := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih =>
    cases w with
    | nil => exact (Nat.not_succ_le_zero _ h).elim
    | cons y w =>
      exact congrArg (List.cons y) (ih (w := w) (Nat.le_of_succ_le_succ h))

theorem project {i n : ℕ} (hi : i ≤ n) (E : List Y → Prop) :
    (∀ᶠ w in (product q i).toFilter, E w) ↔
      (∀ᶠ w in (product q n).toFilter, E (w.take i)) := by
  induction n, hi using Nat.le_induction with
  | base =>
    constructor
    · intro h
      exact (h.and (length q i)).mono fun w hw => by rw [← hw.2,List.take_length]; exact hw.1
    intro h
    exact (h.and (length q i)).mono fun w hw => by
      have e := hw.1
      rwa [← hw.2,List.take_length] at e
  | succ n hi ih =>
    rw [ih,at_step]
    have eq (w : List Y) (b : Y) (hw : w.length = n) :
        (w ++ [b]).take i = w.take i :=
      take_before b (by rw [hw]; exact hi)
    constructor
    · intro h
      exact Eventually.of_forall fun b => (h.and (length q n)).mono fun w hw => by
        rw [eq w b hw.2]
        exact hw.1
    intro h
    obtain ⟨b,hb⟩ := h.exists
    exact (hb.and (length q n)).mono fun w hw => by rw [← eq w b hw.2]; exact hw.1

theorem laws (hc : ∀ i, Intersects ℕ (q i)) (hi : ∀ i, Intersects I (q i)) :
    TowerLaws I (fun n => product q (n+1)) :=
  ⟨fun _ => length q _,fun _ => complete q hc _,fun _ => complete q hi _,
    fun _ _ h => project q (Nat.succ_le_succ h)⟩

theorem pure_lift (b : Y) (h : ∀ i, q i = pure b) :
    Lifts (fun n => product q (n+1)) := by
  have witness (n : ℕ) (E : List Y → Prop) (he : ∀ᶠ w in (product q n).toFilter, E w) :
      E (past (fun _ => b) n) := by
    induction n generalizing E with
    | zero => exact (at_zero q E).mp he
    | succ n ih =>
      rw [snoc]
      rw [at_step,h] at he
      exact ih (fun w => E (w ++ [b])) he
  exact fun E he => ⟨fun _ => b,fun n => witness (n+1) (E n) (he n)⟩

/-- At two adjacent nonprincipal coordinates the later value is
smaller. Quantify over all presentations of the word to avoid indexing
an arbitrary list outside the support of its measure. -/
def falls (r : Y → Y → Prop) (w : List Y) : Prop :=
  ∀ (t : List Y) a b, w = (t ++ [a]) ++ [b] → r b a

theorem falls_large {r : Y → Y → Prop} {n : ℕ}
    (h : ∀ᶠ b in (q (n+1)).toFilter, ∀ᶠ a in (q n).toFilter, r b a) :
    ∀ᶠ w in (product q (n+2)).toFilter, falls r w := by
  rw [at_step]
  apply h.mono
  intro b hb
  rw [at_step]
  apply hb.mono
  intro a ha
  apply Eventually.of_forall
  intro w t u v e
  have he := congrArg List.reverse e
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,List.cons.injEq] at he
  rw [← he.1,← he.2.1]
  exact ha

theorem no_lift {r : Y → Y → Prop} (wf : WellFounded r) (m : ℕ)
    (h : ∀ n, m ≤ n → ∀ᶠ b in (q (n+1)).toFilter, ∀ᶠ a in (q n).toFilter, r b a) :
    ¬ Lifts (fun n => product q (n+1)) := by
  intro lift
  let E := fun j w => ∀ n, j = n+1 → m ≤ n → falls r w
  have big (j) : ∀ᶠ w in (product q (j+1)).toFilter, E j w := by
    cases j with
    | zero => exact Eventually.of_forall fun _ n e => (Nat.succ_ne_zero n e.symm).elim
    | succ j =>
      by_cases hj : m ≤ j
      · exact (falls_large q (h j hj)).mono fun _ hw _ _ _ => hw
      exact Eventually.of_forall fun _ n e hn => (hj ((Nat.succ.inj e).symm ▸ hn)).elim
  obtain ⟨z,hz⟩ := lift E big
  have down (n) (hn : m ≤ n) : r (z (n+1)) (z n) := by
    apply hz (n+1) n rfl hn (past z n)
    rw [snoc z (n+1),snoc z n]
  have avoid (a : Y) : ∀ n, m ≤ n → z n ≠ a := by
    refine wf.induction (C := fun b => ∀ n, m ≤ n → z n ≠ b) a ?_
    intro b ih n hn eq
    subst b
    exact ih _ (down n hn) (n+1) (Nat.le_succ_of_le hn) rfl
  exact avoid (z m) m (Nat.le_refl _) rfl

theorem agree {q' : ℕ → Ultrafilter Y} {n : ℕ} (h : ∀ i, i < n → q i = q' i) :
    product q n = product q' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [product,h n (Nat.lt_succ_self _),ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

end Reverse
end
end Replay.Hom
