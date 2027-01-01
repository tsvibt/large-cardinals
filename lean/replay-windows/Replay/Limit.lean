module
public import Replay.Projection

@[expose] public section

/-! Prefix limits along one free ultrafilter. All quantifiers over finite
choices below remain *inside* the horizon predicate. -/
set_option autoImplicit false
open Filter
namespace Replay
namespace Upper

noncomputable section

abbrev U : Filter ℕ := (hyperfilter ℕ).toFilter
abbrev Words := (n : ℕ) → Word n
abbrev Tables (d : ℕ) := (n : ℕ) → Table d n

theorem large (j : ℕ) : ∀ᶠ n in U, j < n :=
  (eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop

/-- The Challenger can depend on n. If the conclusion fails, choose a
counterexample separately at each failing n. -/
theorem combine {X : ℕ → Type} (x : ∀ n, X n) {P : (n : ℕ) → X n → Prop}
    (h : ∀ f : (n : ℕ) → X n, ∀ᶠ n in U, P n (f n)) : ∀ᶠ n in U, ∀ v, P n v := by
  classical
  have aux : ∀ n, ∃ v : X n, P n v → ∀ u, P n u := by
    intro n
    by_cases ha : ∀ u, P n u
    · exact ⟨x n, fun _ => ha⟩
    · obtain ⟨v,hv⟩ := not_forall.mp ha
      exact ⟨v, fun hp => (hv hp).elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp aux
  exact (h f).mono fun n hn => hf n hn

theorem finiteList {X : Type} (xs : List X) {P : ℕ → X → Prop}
    (h : ∀ x ∈ xs, ∀ᶠ n in U, P n x) : ∀ᶠ n in U, ∀ x ∈ xs, P n x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h ⊢
    exact (h.1.and (ih h.2))

def bitLim (g : ℕ → Bool) : Bool := by
  classical
  exact decide (∀ᶠ n in U, g n = true)

theorem agrees (g : ℕ → Bool) : ∀ᶠ n in U, g n = bitLim g := by
  classical
  by_cases h : ∀ᶠ n in U, g n = true
  · simp [bitLim, h]
  · have hn : ∀ᶠ n in U, ¬g n = true := Ultrafilter.eventually_not.mpr h
    simpa [bitLim, h] using hn

def bit (w : Words) (j n : ℕ) : Bool := if h : j < n then w n ⟨j,h⟩ else false
def lim (w : Words) : Stream := fun j => bitLim (bit w j)

theorem lim_eq {w : Words} {x : Stream}
    (h : ∀ j, ∀ᶠ n in U, bit w j n = x j) : lim w = x := by
  funext j
  obtain ⟨_,ha,hb⟩ := ((agrees (bit w j)).and (h j)).exists
  exact ha.symm.trans hb

theorem onto : Function.Surjective lim := by
  intro x
  refine ⟨initial x, lim_eq fun j => (large j).mono fun n hn => ?_⟩
  simp [bit, hn, initial]

theorem prefixes (w : Words) (l : ℕ) :
    ∀ᶠ n in U, ∀ h : l ≤ n, trunc (w n) l h = initial (lim w) l := by
  have hs : ∀ᶠ n in U, ∀ i : Fin l, bit w i.val n = lim w i.val :=
    eventually_all.mpr fun i => agrees _
  apply hs.mono
  intro n hn h
  funext i
  simpa [bit, Nat.lt_of_lt_of_le i.isLt h, trunc, initial] using hn i

def tableLim {d : ℕ} (P : Tables d) : InfiniteTable d :=
  fun j x y zs => bitLim (fun n => if h : j < n then P n ⟨j,h⟩ x y zs else false)

theorem reply_lim (p : Strategy) (w : Words) :
    lim (fun n => (p.restrict n).reply (w n)) = p.reply (lim w) := by
  apply lim_eq
  intro j
  apply ((large j).and (prefixes w (obs p.side j))).mono
  rintro n ⟨hj,hw⟩
  simp only [bit, dite_eq_left hj, Policy.reply, Strategy.restrict, Strategy.reply]
  exact congrArg (p.act j) (hw (obs_le p.side ⟨j,hj⟩))

def atN {X : ℕ → Type} (xs : List ((n : ℕ) → X n)) (n : ℕ) : List (X n) :=
  xs.map fun x => x n

theorem output_lim {d : ℕ} (P : Tables d) (x y : Words) (zs : List Words) :
    lim (fun n => output (P n) (x n) (y n) (atN zs n)) =
      readTable (tableLim P) (lim x) (lim y) (zs.map lim) := by
  apply lim_eq
  intro j
  let u := fun i : Fin d => zs.getD i.val zero
  let z := fun i => initial (lim (u i)) (j+1)
  let g := fun n => if h : j < n then
    P n ⟨j,h⟩ (initial (lim x) _) (initial (lim y) _) z else false
  have hs : ∀ᶠ n in U, ∀ i : Fin d, ∀ h : j+1 ≤ n,
      trunc (u i n) (j+1) h = z i := eventually_all.mpr fun i => prefixes _ _
  have hz : lim zero = fun _ => false := by
    apply lim_eq
    intro i
    exact (large i).mono fun n hi => by simp [bit,hi,zero]
  have rhs : readTable (tableLim P) (lim x) (lim y) (zs.map lim) j = bitLim g := by
    unfold readTable
    rw [← hz]
    simp only [getD_map]
    rfl
  rw [rhs]
  apply ((large j).and ((prefixes x (j+1)).and
    ((prefixes y (j+1)).and (hs.and (agrees g))))).mono
  rintro n ⟨hj,hx,hy,hzs,hg⟩
  rw [← hg]
  have H (i : Fin d) : (atN zs n).getD i.val (zero n) = u i n :=
    getD_map (fun f : Words => f n) zs i.val zero
  simp only [bit, dite_eq_left hj, output, hx, hy, H, hzs, g]

end
end Upper
end Replay
