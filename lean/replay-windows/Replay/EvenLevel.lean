module
public import Replay.FlipUpper

@[expose] public section

/-! Compactness for the final universal bit stream. A hit may occur
at a different time on each stream. Only the end of the search
interval must be uniform. No change to the finite game is used. -/
set_option autoImplicit false
namespace Replay.Hom
open Filter Upper

variable {d : ℕ} (P : InfiniteTable d)

def window (a n : ℕ) : Predicate := fun x y zs =>
  ∀ r : Stream, ∃ j, a ≤ j ∧ j < n ∧ readTable P x y (zs ++ [r]) j = true

theorem window_borel (a n : ℕ) : BorelBase (window P a n) := by
  let B := fun (x y : Word n) (zs : List (Word n)) =>
    ∀ r : Stream, ∃ j, a ≤ j ∧ ∃ h : j < n,
      P j (trunc x (j+1) h) (trunc y (j+1) h)
        (fun i => ((zs.map (fun w => trunc w (j+1) h)) ++ [initial r (j+1)]).getD
          i.val (initial (fun _ => false) (j+1))) = true
  have e : window P a n = (fun x y zs =>
      B (initial x n) (initial y n) (zs.map fun z => initial z n)) := by
    funext x y zs
    apply propext
    unfold window B
    apply forall_congr'
    intro r
    apply exists_congr
    intro j
    apply and_congr_right
    intro _
    have bit (h : j < n) :
        readTable P x y (zs ++ [r]) j =
          P j (trunc (initial x n) (j+1) h) (trunc (initial y n) (j+1) h)
            (fun i => (((zs.map (fun z => initial z n)).map (fun w => trunc w (j+1) h))
              ++ [initial r (j+1)]).getD i.val (initial (fun _ => false) (j+1))) := by
      have ee : (zs.map (fun z => initial z n)).map (fun w => trunc w (j+1) h)
          ++ [initial r (j+1)] = (zs ++ [r]).map (fun z => initial z (j+1)) := by
        rw [List.map_map,List.map_append]; rfl
      rw [ee]
      simp only [readTable,getD_map (fun z => initial z (j+1))]; rfl
    exact ⟨fun ⟨h,hit⟩ => ⟨h,(bit h).symm.trans hit⟩,
      fun ⟨h,hit⟩ => ⟨h,(bit h).trans hit⟩⟩
  rw [e]
  exact .cylinder n B

theorem uniform_hit (x y : Stream) (zs : List Stream) (a : ℕ)
    (h : ∀ r, Recurs (readTable P x y (zs ++ [r]))) :
    ∃ n, window P a n x y zs := by
  by_contra bad
  have avoid (n : ℕ) : ∃ r : Stream,
      ¬∃ j, a ≤ j ∧ j < n ∧ readTable P x y (zs ++ [r]) j = true :=
    not_forall.mp (show ¬window P a n x y zs from fun w => bad ⟨n,w⟩)
  obtain ⟨f,hf⟩ := Classical.skolem.mp avoid
  let r : Stream := fun i => bitLim (fun n => f n i)
  obtain ⟨j,aj,hit⟩ := h r a
  have close : ∀ᶠ n in U, ∀ i : Fin (j+1), f n i.val = r i.val :=
    eventually_all.mpr fun i => agrees (fun n => f n i.val)
  obtain ⟨n,jn,hn⟩ := ((large j).and close).exists
  apply hf n
  refine ⟨j,aj,jn,?_⟩
  have same (u : Stream) : readTable P x y (zs ++ [u]) j =
      P j (initial x _) (initial y _)
        (fun i => ((zs.map (fun z => initial z (j+1))) ++ [initial u (j+1)]).getD
          i.val (initial (fun _ => false) (j+1))) := by
    rw [show zs.map (fun z => initial z (j+1)) ++ [initial u (j+1)] =
      (zs ++ [u]).map (fun z => initial z (j+1)) from by rw [List.map_append]; rfl]
    simp only [readTable,getD_map (fun z => initial z (j+1))]
  have eq : initial (f n) (j+1) = initial r (j+1) := funext hn
  rw [same,eq,← same]
  exact hit

theorem final_borel : BorelBase (fun x y zs => ∀ r, Recurs (readTable P x y (zs ++ [r]))) := by
  have e : (fun x y zs => ∀ r, Recurs (readTable P x y (zs ++ [r]))) =
      (fun x y zs => ∀ a, ∃ n, window P a n x y zs) := by
    funext x y zs
    apply propext
    refine ⟨fun h a => uniform_hit P x y zs a h,?_⟩
    intro h r a
    obtain ⟨_,w⟩ := h a
    obtain ⟨j,aj,_,hit⟩ := w r
    exact ⟨j,aj,hit⟩
  rw [e]
  have h := BorelBase.neg (BorelBase.union _ (fun a =>
    BorelBase.neg (BorelBase.union (window P a) (window_borel P a))))
  simpa only [not_exists,not_forall,not_not] using h

theorem paired_level {F : Predicate}
    (h : BorelBase (fun x y zs => ∀ r, F x y (zs ++ [r]))) (k : ℕ) :
    PiLevel (k+k) (signed (k+k+1) false F) := by
  induction k with
  | zero =>
    have e : signed 1 false F = (fun x y zs => ∀ r, F x y (zs ++ [r])) := by
      funext x y zs
      simp [signed,Alt]
    exact (congrArg (PiLevel 0) e).mpr (.base h)
  | succ k ih =>
    rw [show k.succ+k.succ = k+k+1+1 by omega,signed_step,signed_step]
    exact .step (.step ih)

/-- The same hypothesis suffices for depths 2k+1 and 2k+2. -/
theorem even_det (k : ℕ) (h : TreesAt (k+k+1)) : Det (k+k+2) := by
  intro T
  let F : Predicate := fun x y zs => Recurs (readTable T y (dropBit x) zs)
  have hf : PiLevel (k+k+1) (signed (k+k+2) true F) := by
    rw [signed_step]
    exact .step (paired_level (F := F) (delayed_base (final_borel T)) k)
  apply determines_of_dual
  have eq : dual (payoff T) = (fun x y => signed (k+k+2) true F x y []) := by
    funext x y
    simp [dual,payoff,signed,F]
  rw [eq]
  exact (h _ hf).determined

theorem paired_upper (k : ℕ) (h : TreesAt (k+k+1)) :
    (Qd (k+k+1) ∧ RWd (k+k+1)) ∧ (Qd (k+k+2) ∧ RWd (k+k+2)) :=
  ⟨fixed_of_trees h,fixed_upper (even_det k h)⟩

end Replay.Hom

namespace Replay.Refutation.Hilbert.W
open Hom

variable {D : Type} {R : D → D → Prop} {b : D} {k : ℕ}

/-- With the two representation theorems, 2k Woodins and a measurable
suffice at both depths. In particular k = 0 uses a measurable alone. -/
theorem Stack.paired_fixed (s : Stack R (k+k) b) (ms : RepresentationInputs R) :
    (Qd (k+k+1) ∧ RWd (k+k+1)) ∧ (Qd (k+k+2) ∧ RWd (k+k+2)) :=
  paired_upper k (s.trees ms)

/-- The direct construction of the starting tower uses one more
Woodin, with just the flip as external representation input. -/
theorem Stack.paired_flip (s : Stack R (k+k+1) b) (M : FullRank R)
    (ms : ∀ d, Woodin R d → FlipAt R d) :
    (Qd (k+k+1) ∧ RWd (k+k+1)) ∧ (Qd (k+k+2) ∧ RWd (k+k+2)) :=
  paired_upper k (s.flip_trees M ms)

end Replay.Refutation.Hilbert.W
