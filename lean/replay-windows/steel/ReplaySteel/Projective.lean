module
public import ReplaySteel.Reals

@[expose] public section

/-! Represent Replay payoffs by the projective sets to which Steel's theorem applies. -/

open FirstOrder FirstOrder.Language SetModel
open Replay.Hom.Code
open Filter
namespace ReplaySteel
noncomputable section

universe u
variable {V : Type u} [L.Structure V] [IsZFC V]

def Digits (w : ℕ → V) (x : V) : Prop :=
  ∀ n : V, n ∈ (omega : V) → ∀ᶠ i in atTop, app (w i) n = app x n

variable {w : ℕ → V} {x : V}

theorem Digits.even (h : Digits w x) : Digits (fun i => evn (w i)) (evn x) := by
  intro n hn
  simp only [app_evn hn]
  exact h _ (dbl_mem hn)

theorem Digits.oddPart (h : Digits w x) : Digits (fun i => odd (w i)) (odd x) := by
  intro n hn
  simp only [app_odd hn]
  exact h _ (succ_mem_omega (dbl_mem hn))

theorem Digits.tapes (h : Digits w x) : Converges (fun i => tape (w i)) (tape x) :=
  fun j => (h _ (num_mem_omega j)).mono fun _ e =>
    congrArg (Function.invFun (num : ℕ → V)) e

theorem Digits.streams (h : Digits w x) : Bits (fun i => bits (w i)) (bits x) :=
  read_limit h.tapes

def Represents (P : V → Prop) : Prop :=
  ∃ A : V, DerivedModel.IsProj A ∧ ∀ r : V, r ∈ Rl V → (r ∈ A ↔ P r)

theorem Represents.neg {P : V → Prop} (h : Represents P) :
    Represents (fun r => ¬ P r) := by
  obtain ⟨A,hA,e⟩ := h
  refine ⟨Rl V \ A,fun C c n p => n A (hA C c n p),fun r hr => ?_⟩
  exact ⟨fun h hp => (SetModel.mem_sdiff.1 h).2 ((e r hr).2 hp),
    fun hn => SetModel.mem_sdiff.2 ⟨hr,fun h => hn ((e r hr).1 h)⟩⟩

theorem Represents.projectAlong {α : Type} {P : V → α → Prop} {f : V → α}
    (onto : ∀ t, ∃ y, y ∈ Rl V ∧ f y = t)
    (h : Represents (fun z => P (evn z) (f (odd z)))) :
    Represents (fun r => ∃ t, P r t) := by
  obtain ⟨A,hA,e⟩ := h
  refine ⟨DerivedModel.exRl A,fun C c n p => p A (hA C c n p),fun r hr => ?_⟩
  rw [DerivedModel.exRl,mem_sep,and_iff_right hr]
  have eq (y : V) (hy : y ∈ Rl V) : jn r y ∈ A ↔ P r (f y) := by
    rw [e _ (jn_mem hr hy)]
    change P (evn (jn r y)) (f (odd (jn r y))) ↔ P r (f y)
    rw [evn_jn hr hy,odd_jn hr hy]
  constructor
  · rintro ⟨y,hy,hj⟩
    exact ⟨f y,(eq y hy).mp hj⟩
  · rintro ⟨t,ht⟩
    obtain ⟨y,hy,rfl⟩ := onto t
    exact ⟨y,hy,(eq y hy).mpr ht⟩

/-- The code is the tree of all prefixes that occur in the closed set.
Choose one extension for each length to prove the converse. -/
theorem rep_closed (H : FullOmega V) {P : V → Prop}
    (hc : ∀ (s : ℕ → V) (r : V), Digits s r → (∀ i, P (s i)) → P r) :
    Represents P := by
  obtain ⟨T,hT⟩ := H.prefixSet fun s => ∃ y, y ∈ Rl V ∧ P y ∧ rst y (dom s) = s
  refine ⟨sep (Rl V) (fun r => ∀ n, n ∈ (omega : V) → rst r n ∈ T),
    fun _ c _ _ => c T,fun r hr => ?_⟩
  rw [mem_sep,and_iff_right hr]
  have fr := mem_Rl.1 hr
  have extn (n : V) (hn : n ∈ (omega : V)) :
      rst r n ∈ T ↔ ∃ y, y ∈ Rl V ∧ P y ∧ rst y n = rst r n := by
    rw [hT,and_iff_right (fr.rst_mem_FinSeq hn),(fr.rst (mem_omega_subset hn)).dom_eq]
  constructor
  · intro h
    obtain ⟨s,hs⟩ := Classical.skolem.mp fun i : ℕ =>
      (extn _ (num_mem_omega i)).mp (h _ (num_mem_omega i))
    refine hc s r ?_ (fun i => (hs i).2.1)
    intro n hn
    obtain ⟨j,rfl⟩ := H.standard hn
    apply (eventually_ge_atTop (j+1)).mono
    intro i hi
    have inside : (num j : V) ∈ num i := num_mem_num (show j < i from hi)
    have sub := mem_omega_subset (num_mem_omega (V := V) i)
    rw [← (mem_Rl.1 (hs i).1).app_rst sub inside,(hs i).2.2,fr.app_rst sub inside]
  · exact fun h n hn => (extn n hn).mpr ⟨r,hr,h,rfl⟩

/-- A play together with any previously projected tracks, read from a single real. -/
structure View (M : Type u) [L.Structure M] [IsZFC M] where
  left : M → Replay.Stream
  right : M → Replay.Stream
  more : M → List Replay.Stream
  cont : ∀ (s : ℕ → M) (r : M), Digits s r →
    Bits (fun i => left (s i)) (left r) ∧ Bits (fun i => right (s i)) (right r) ∧
      Tracks (fun i => more (s i)) (more r)

def View.start : View V where
  left x := bits (evn x)
  right x := bits (odd x)
  more _ := []
  cont _ _ h := ⟨h.even.streams,h.oddPart.streams,fun _ => Eventually.of_forall fun _ => rfl⟩

def View.add (v : View V) : View V where
  left x := v.left (evn x)
  right x := v.right (evn x)
  more x := v.more (evn x) ++ [bits (odd x)]
  cont _ _ h := by
    obtain ⟨a,b,c⟩ := v.cont _ _ h.even
    exact ⟨a,b,extra c h.oddPart.streams⟩

theorem rep_projective (H : FullOmega V) {P : Replay.Predicate}
    (hp : Replay.Projective P) (v : View V) :
    Represents (fun r => P (v.left r) (v.right r) (v.more r)) := by
  induction hp generalizing v with
  | @base P hb =>
    obtain ⟨C,hc,e⟩ := (both hb).1
    simp only [e]
    apply Represents.projectAlong (f := tape) (P := fun r t =>
      C (v.left r) (v.right r) (v.more r) t) H.onto
    apply rep_closed H
    intro s r h hs
    obtain ⟨a,b,c⟩ := v.cont _ _ h.even
    exact hc (fun i => v.left (evn (s i))) (fun i => v.right (evn (s i)))
      (fun i => v.more (evn (s i))) (fun i => tape (odd (s i))) _ _ _ _
      a b c h.oddPart.tapes (Eventually.of_forall hs)
  | neg _ ih => exact (ih v).neg
  | @proj P _ ih =>
    exact Represents.projectAlong (f := bits)
      (P := fun r z => P (v.left r) (v.right r) (v.more r ++ [z])) H.ontoBits (ih v.add)

end
end ReplaySteel
