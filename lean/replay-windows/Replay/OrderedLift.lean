module
public import Replay.OrderedDraw

@[expose] public section

/-! A lift exists exactly when the quantifier order is well founded.
At coordinate i, meet all countably many residual tests whose earlier
arguments have already been chosen. -/
set_option autoImplicit false
namespace Replay.Hom.Ordered
open ClosedGame Filter
noncomputable section
open scoped Classical
variable {I Y : Type} (s : Seed I Y) (r : Order) (b : Y)

def TestAt (E : ℕ → List Y → Prop) (n : ℕ) (f : ℕ → Y) := E n (past f (n+1))

variable (E : ℕ → List Y → Prop)

theorem select_one (i : ℕ) (g : ℕ → Y) :
    ∃ y, ∀ (l : List ℕ) (n : ℕ), good s (i :: l) g (TestAt E n) →
      good s l (setAt g i y) (TestAt E n) := by
  let B := fun l n y => good s (i :: l) g (TestAt E n) → good s l (setAt g i y) (TestAt E n)
  have each (l n) : ∀ᶠ y in s.μ.toFilter, B l n y := by
    by_cases h : good s (i :: l) g (TestAt E n)
    · exact ((step s i l g _).mp h).mono fun _ hy _ => hy
    exact Eventually.of_forall fun _ hh => (h hh).elim
  obtain ⟨y,hy⟩ := (s.countable (fun j y => ∀ n, B (decode j) n y)
    (fun j => s.countable (B (decode j)) (each (decode j)))).exists
  exact ⟨y,fun l => by simpa only [decode_encode] using hy (encode l)⟩

def frontValues (i : ℕ) (u : ∀ j, r.lt j i → Y) : ℕ → Y :=
  fun j => if h : r.lt j i then u j h else b

def fill (wf : WellFounded r.lt) : ℕ → Y :=
  wf.fix (fun i u => Classical.choose (select_one s E i (frontValues r b i u)))

theorem solve (wf : WellFounded r.lt) (n : ℕ)
    (big : good s (r.run (n+1)) (fun _ => b) (TestAt E n)) :
    TestAt E n (fill s r b E wf) := by
  let f := fill s r b E wf
  have skip (l : List ℕ) (g : ℕ → Y)
      (old : ∀ j, j < n+1 → j ∉ l → g j = f j) :
      good s l g (TestAt E n) → good s l f (TestAt E n) := by
    apply (agree s l g f _ ?_).mp
    intro u v e
    unfold TestAt
    have eq (j) (hj : j < n+1) : u j = v j := by
      apply e
      by_cases h : j ∈ l
      · exact Or.inr h
      exact Or.inl (old j hj h)
    rw [past_eq eq]
  have go (l : List ℕ) (sorted : l.Pairwise r.lt)
      (final : ∀ i ∈ l, ∀ j, j < n+1 → r.lt i j → j ∈ l)
      (ok : good s l f (TestAt E n)) : TestAt E n f := by
    induction l with
    | nil => exact ok
    | cons i l ih =>
      obtain ⟨hd,tl⟩ := List.pairwise_cons.mp sorted
      let g := frontValues r b i (fun j _ => f j)
      have ok' : good s (i :: l) g (TestAt E n) := by
        apply (agree s (i :: l) f g _ ?_).mp ok
        intro u v e
        unfold TestAt
        have eq (j) (hj : j < n+1) : u j = v j := by
          apply e
          by_cases ji : r.lt j i
          · exact Or.inl (by simp [g,frontValues,ji])
          by_cases je : j = i
          · exact Or.inr (List.mem_cons.mpr (Or.inl je))
          exact Or.inr (final i (by simp) j hj ((r.total je).resolve_left ji))
        rw [past_eq eq]
      have fi : f i = Classical.choose (select_one s E i g) := by
        change wf.fix (fun k u => Classical.choose (select_one s E k (frontValues r b k u))) i = _
        rw [WellFounded.fix_eq]
        rfl
      have nextTest : good s l (setAt g i (f i)) (TestAt E n) := by
        rw [fi]
        exact Classical.choose_spec (select_one s E i g) l n ok'
      apply ih tl
      · intro j hj k hk jk
        have ik := r.trans (hd j hj) jk
        exact (List.mem_cons.mp (final i (by simp) k hk ik)).resolve_left
          (fun e => r.asym ik (by rw [e] at ik ⊢; exact ik))
      apply skip l _ _ nextTest
      intro j hj hjl
      by_cases je : j = i
      · simp [setAt,je]
      have ji : r.lt j i := (r.total je).resolve_right fun ij =>
        hjl ((List.mem_cons.mp (final i (by simp) j hj ij)).resolve_left je)
      simp [setAt,je,g,frontValues,ji]
  exact go _ (r.sorted _) (fun _ _ _ hj _ => (r.mem_run _ _).mpr hj)
    (skip _ _ (fun j hj h => (h ((r.mem_run j _).mpr hj)).elim) big)

theorem lift (wf : WellFounded r.lt) : Lifts (measures s r b) :=
  fun E h => ⟨fill s r b E wf,fun n => solve s r b E wf n (h n)⟩

theorem read_one (l : List ℕ) (g : ℕ → Y) (j : ℕ) (P : Y → Prop)
    (h : j ∈ l) (hp : ∀ᶠ a in s.μ.toFilter, P a) :
    good s l g (fun f => P (f j)) := by
  have fixed (t : List ℕ) (u : ℕ → Y) (absent : j ∉ t) (hu : P (u j)) :
      good s t u (fun f => P (f j)) := by
    induction t generalizing u with
    | nil => exact hu
    | cons i t ih =>
      simp only [List.mem_cons,not_or] at absent
      rw [step]
      exact Eventually.of_forall fun a => ih _ absent.2 (by simpa [setAt,absent.1] using hu)
  induction l generalizing g with
  | nil => exact (List.not_mem_nil h).elim
  | cons i l ih =>
    rw [step]
    by_cases hl : j ∈ l
    · exact Eventually.of_forall fun _ => ih _ hl
    have e := (List.mem_cons.mp h).resolve_right hl
    exact hp.mono fun a ha => fixed l _ hl (by simpa [setAt,e] using ha)

theorem held (l : List ℕ) (g : ℕ → Y) (j : ℕ) (h : j ∉ l) :
    good s l g (fun f => f j = g j) := by
  induction l generalizing g with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at h
    rw [step]
    refine Eventually.of_forall fun a => ?_
    have q := ih (setAt g i a) h.2
    rwa [show setAt g i a j = g j from ite_eq_right h.1] at q

theorem pair (l : List ℕ) (g : ℕ → Y) (hl : l.Pairwise r.lt)
    {i j : ℕ} (hi : i ∈ l) (hj : j ∈ l) (ij : r.lt i j) :
    good s l g (fun f => s.rel (f i) (f j)) := by
  induction l generalizing g with
  | nil => exact (List.not_mem_nil hi).elim
  | cons k l ih =>
    obtain ⟨hd,tl⟩ := List.pairwise_cons.mp hl
    rw [step]
    rcases List.mem_cons.mp hi with e|hi
    · subst k
      have jl := (List.mem_cons.mp hj).resolve_left (fun e => r.asym ij (by rw [e] at ij ⊢; exact ij))
      have il : i ∉ l := fun h => r.asym (hd i h) (hd i h)
      apply s.tails.mono
      intro a ha
      have h := (read_one s l (setAt g i a) j (s.rel a) jl ha)
      unfold good at h
      exact (h.and (held s l (setAt g i a) i il)).mono fun f hf => by
        rw [hf.2,show setAt g i a i = a from ite_eq_left rfl]
        exact hf.1
    have jl := (List.mem_cons.mp hj).resolve_left (fun e => r.asym ij (e.symm ▸ hd i hi))
    exact Eventually.of_forall fun _ => ih _ tl hi jl

theorem wf_of_lift (h : Lifts (measures s r b)) : WellFounded r.lt := by
  let E := fun (n : ℕ) (w : List Y) => ∀ i j, i < n+1 → j < n+1 → r.lt i j →
    s.rel (w.getD i b) (w.getD j b)
  have big (n : ℕ) : ∀ᶠ w in (measures s r b n).toFilter, E n w := by
    have cc := (laws s r b).2.1 n
    unfold E
    apply cc
    intro i
    apply cc
    intro j
    by_cases yes : i < n+1 ∧ j < n+1 ∧ r.lt i j
    · have a := pair s r _ (fun _ => b) (r.sorted (n+1))
        ((r.mem_run i _).mpr yes.1) ((r.mem_run j _).mpr yes.2.1) yes.2.2
      unfold good at a
      exact a.mono fun f hf hi hj _ => by
        rw [get_past _ _ hi,get_past _ _ hj]
        exact hf
    exact Eventually.of_forall fun _ hi hj ij => (yes ⟨hi,hj,ij⟩).elim
  obtain ⟨z,hz⟩ := h E big
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨u,hu⟩ =>
    (wellFounded_iff_isEmpty_descending_chain.mp s.wf).false ⟨fun i => z (u i),?_⟩⟩
  intro i
  have h₁ : u (i+1) < u (i+1) + u i + 1 := by omega
  have h₂ : u i < u (i+1) + u i + 1 := by omega
  have e := hz _ _ _ h₁ h₂ (hu i)
  rwa [get_past _ _ h₁,get_past _ _ h₂] at e

theorem lifts_iff : Lifts (measures s r b) ↔ WellFounded r.lt :=
  ⟨wf_of_lift s r b,lift s r b⟩

end
end Replay.Hom.Ordered
