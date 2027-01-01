module
public import Replay.ComparisonTree

@[expose] public section

/-! One system of supports for all plays and tapes. Every supported
branch realizes a lift. When all tapes fail, one well-founded relation
decreases on every supported edge, with no residual null sets. -/
set_option autoImplicit false
namespace Replay.Hom.Comparison
open Code ClosedGame Filter Descent
variable {I V Y : Type}

theorem fixed_tracks {μ : Ultrafilter V} (cc : Intersects ℕ μ) (f : V → List Stream) :
    ∃ z, ∀ᶠ w in μ.toFilter, f w = z := by
  obtain ⟨n,h⟩ := constant_nat cc (fun w => (f w).length)
  induction n generalizing f with
  | zero =>
    exact ⟨[],h.mono fun _ e => List.length_eq_zero_iff.mp e⟩
  | succ n ih =>
    let first := fun w => (f w).headD (fun _ => false)
    obtain ⟨a,ha⟩ := constant_stream cc first
    obtain ⟨t,ht⟩ := ih (fun w => (f w).tail) (h.mono fun w e => by
      rw [List.length_tail,e,Nat.succ_sub_one])
    refine ⟨a :: t,((h.and ha).and ht).mono ?_⟩
    rintro w ⟨⟨len,head⟩,tail⟩
    rw [← head,← tail]
    unfold first
    cases e : f w with
    | nil => rw [e] at len; exact (Nat.succ_ne_zero _ len.symm).elim
    | cons => rfl

theorem fixed_public {μ : Ultrafilter V} (cc : Intersects ℕ μ) (f : V → Public) :
    ∃ p, ∀ᶠ w in μ.toFilter, f w = p := by
  obtain ⟨x,hx⟩ := constant_stream cc (fun w => (f w).1)
  obtain ⟨y,hy⟩ := constant_stream cc (fun w => (f w).2.1)
  obtain ⟨z,hz⟩ := fixed_tracks cc (fun w => (f w).2.2)
  exact ⟨(x,y,z),(hx.and (hy.and hz)).mono fun w h =>
    Prod.ext h.1 (Prod.ext h.2.1 h.2.2)⟩

theorem intersect_public {μ : Ultrafilter V} (cc : Intersects ℕ μ) :
    Intersects Public μ := by
  intro E h
  have pick (w : V) : ∃ p, E p w → ∀ q, E q w := by
    by_cases b : ∀ p, E p w
    · exact ⟨(fun _ => false,fun _ => false,[]),fun _ => b⟩
    obtain ⟨p,hp⟩ := not_forall.mp b
    exact ⟨p,fun e => (hp e).elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp pick
  obtain ⟨p,hp⟩ := fixed_public cc f
  exact (hp.and (h p)).mono fun w hw => hf w (by rw [hw.1]; exact hw.2)

/-- A single bad family of tests, or trivial tests in the positive case. -/
theorem choose_tests (μ : ℕ → Ultrafilter (List Y)) :
    ∃ F : ℕ → List Y → Prop, (∀ n, ∀ᶠ w in (μ n).toFilter, F n w) ∧
      ((∃ v : ℕ → Y, ∀ n, F n (past v (n+1))) → Lifts μ) := by
  by_cases h : Lifts μ
  · exact ⟨fun _ _ => True,fun _ => Eventually.of_forall fun _ => trivial,fun _ => h⟩
  unfold Lifts at h
  obtain ⟨F,hF⟩ := not_forall.mp h
  obtain ⟨big,bad⟩ := not_imp.mp hF
  exact ⟨F,big,fun v => (bad v).elim⟩

structure Support (T : WeakTower I Y) where
  F : Public → Tests Y
  large : ∀ p u n, ∀ᶠ w in (T.μ (withTape p u) n).toFilter, F p u n w
  forces : ∀ p u, (∃ v : ℕ → Y, ∀ n, F p u n (past v (n+1))) →
    Lifts (T.μ (withTape p u))

theorem support_exists (T : WeakTower I Y) : Nonempty (Support T) := by
  obtain ⟨F,hF⟩ := Classical.skolem.mp (fun p : Public => Classical.skolem.mp
    (fun u : Tape => choose_tests (T.μ (withTape p u))))
  exact ⟨⟨F,fun p u => (hF p u).1,fun p u => (hF p u).2⟩⟩

namespace Support
variable {T : WeakTower I Y} (S : Support T)

def keep (a : Window) (v : List ℕ) (i : ℕ) (w : List Y) : Prop :=
  ∀ q u, window q i = a → past u (i+1) = v → S.F q u i w

def safe (a : Window) (v : List ℕ) (n : ℕ) (w : List Y) : Prop :=
  w.length = n+1 ∧ ∀ i, i ≤ n →
    S.keep (a.1.take (i+1),a.2.1.take i,a.2.2.map fun z => z.take (i+1))
      (v.take (i+1)) i (w.take (i+1))

def atNode (p : Public) (u : Tape) (n : ℕ) := S.safe (window p n) (past u (n+1)) n

theorem safe_iff (p : Public) (u : Tape) (n : ℕ) (w : List Y) :
    S.atNode p u n w ↔ w.length = n+1 ∧ ∀ i, i ≤ n →
      S.keep (window p i) (past u (i+1)) i (w.take (i+1)) := by
  unfold atNode safe
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro le
  simp only [window,List.map_map,Function.comp_def,past_take _ le,
    past_take _ (Nat.succ_le_succ le)]

theorem keep_large (p : Public) (u : Tape) (i : ℕ) :
    ∀ᶠ w in (T.μ (withTape p u) i).toFilter, S.keep (window p i) (past u (i+1)) i w := by
  have cc := (T.laws (withTape p u)).2.1 i
  unfold keep
  apply intersect_public cc
  intro q
  apply intersect_tapes cc
  intro v
  by_cases h : window q i = window p i
  · by_cases e : past v (i+1) = past u (i+1)
    · rw [← T.depends _ _ i (same_input h e)]
      exact (S.large q v i).mono fun _ hw _ _ => hw
    exact Eventually.of_forall fun _ _ e' => (e e').elim
  exact Eventually.of_forall fun _ h' => (h h').elim

theorem supported (p : Public) (u : Tape) (n : ℕ) :
    ∀ᶠ w in (T.μ (withTape p u) n).toFilter, S.atNode p u n w := by
  have law := T.laws (withTape p u)
  have h : ∀ᶠ w in (T.μ (withTape p u) n).toFilter,
      ∀ i : Fin (n+1), S.keep (window p i.val) (past u (i.val+1)) i.val (w.take (i.val+1)) :=
    eventually_all.mpr fun i => (law.2.2.2 _ _ (Nat.le_of_lt_succ i.isLt)
      (S.keep (window p i.val) (past u (i.val+1)) i.val)).mp (S.keep_large p u i.val)
  exact ((law.1 n).and h).mono fun w hw =>
    (S.safe_iff p u n w).mpr ⟨hw.1,fun i hi => hw.2 ⟨i,Nat.lt_succ_of_le hi⟩⟩

theorem closed_iff (p : Public) (u : Tape) :
    (∃ v : ℕ → Y, ∀ n, S.atNode p u n (past v (n+1))) ↔ Lifts (T.μ (withTape p u)) := by
  constructor
  · rintro ⟨v,h⟩
    refine S.forces p u ⟨v,fun n => ?_⟩
    have a := ((S.safe_iff p u n _).mp (h n)).2 n (Nat.le_refl _) p u rfl rfl
    rwa [past_take v (Nat.le_refl _)] at a
  intro lift
  exact lift _ (S.supported p u)

theorem no_path [Nonempty Y] (p : Public) (h : ¬T.accept p.1 p.2.1 p.2.2) :
    WellFounded (edge (S.F p)) := by
  exact edge_wf _ fun u ex => h ⟨u,S.forces p u ex⟩

theorem falls [Nonempty Y] (p : Public) (u : Tape) (n : ℕ) (w : List Y)
    (hw : S.atNode p u (n+1) w) :
    edge (S.F p) (stage u w (n+1)) (stage u w n) := by
  obtain ⟨len,g⟩ := (S.safe_iff p u (n+1) w).mp hw
  obtain ⟨v,rfl⟩ := realize_list w (n+2) len
  refine ⟨u,v,n,?_,?_,?_⟩
  · unfold stage
    rw [past_take _ (Nat.le_refl _)]
  · unfold stage
    rw [past_take _ (Nat.le_succ _)]
  intro i hi a e
  have t := g i hi p a rfl e
  rwa [past_take v (Nat.succ_le_succ hi)] at t

end Support
end Replay.Hom.Comparison
