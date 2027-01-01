import Replay

/-! Regression tests for cut endpoints, the birth exemption, and the public
policy convention. No exhaustive enumeration of boards is needed. -/
set_option autoImplicit false
open Replay

example (d : ℕ) : RWin d 1 2 := RWin_of_q (q_one d)

example (d : ℕ) : ¬ q d 4 16 := by
  intro h
  have e := q_growth h (by decide)
  exact absurd e (by decide)

namespace Tests

def pulse (d : ℕ) : Board d 6 := fun j _ _ _ _ => decide (j.val = 4)

theorem step {d k m : ℕ} {B S R} (h : Feedback (pulse d) (k+1) m B S R)
    (f : Ticket (Word 6)) (hf : f ∈ B) :
    ∃ b B' S' r, Check R m b ∧ f ∈ B' ∧ Feedback (pulse d) k b B' S' (r :: R) := by
  rw [Feedback] at h
  obtain ⟨_,_,_,_,b,hb,hw⟩ := (h.1 f hf (zero 6)).finish
  exact ⟨b,_,_,_,hb,List.mem_cons_of_mem _ hf,hw⟩

/-- The only possible cuts are 4, 5, 6. The first row has just the
physical fifth bit, so the two mandatory inspections disagree. -/
theorem obstruction (d : ℕ) : ¬ RWin d 3 6 := by
  intro h
  obtain ⟨p,hp⟩ := h (pulse d)
  let f := register (sectionAt (pulse d) (zero 6)) p
  rw [Feedback] at hp
  obtain ⟨zs,_,_,_,a,ha,h1⟩ := (hp.1 f List.mem_cons_self (zero 6)).finish
  obtain ⟨b,_,_,_,hb,hf,h2⟩ := step h1 f (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨c,_,_,_,hc,_⟩ := step h2 f hf
  have h3 := ha.1
  have h4 := hb.1
  have h5 := hc.1
  have h6 := hc.2.1
  have word (j : Fin 6) : (f (zero 6)).out zs j = true ↔ j.val = 4 := by
    simp only [f,register]
    split <;> simp [output,sectionAt,pulse]
  have live := (List.forall_mem_cons.mp hb.2.2).1.mp
    ⟨⟨4,by decide⟩,by simp; omega,by simp; omega,(word _).mpr rfl⟩
  obtain ⟨j,hj,_,hw⟩ := (List.forall_mem_cons.mp (List.forall_mem_cons.mp hc.2.2).2).1.mpr live
  have := (word j).mp hw
  omega

end Tests

/- Exercise the executable minimax at tiny horizons. -/
#guard Verifier.qTest 0 0 0
#guard Verifier.rwTest 0 0 0
#guard !Verifier.qTest 0 1 1
#guard !Verifier.rwTest 0 1 1

namespace Tests
open Product Product.Family Logic

/-- A real derivation of the translated bounded matrix b = a.
Use the axiom asserting the existence of zero, then take b to be a. -/
theorem copy_total :
    Two.Provable Theory (ArForm.eq (.var 0) (.var 1)).piTwo := by
  have ar : Two.Derives Theory [] Two.robinson := .axm ⟨.arithmetic,rfl⟩
  have hz : Two.Derives Theory [] (.exNum (.isZero 0)) := ar.left.left.left
  apply Two.Derives.allNumI
  apply Two.Derives.exNumI (i := 0)
  apply Two.Derives.exNumE hz
  apply Two.Derives.exNumI (i := 0)
  apply Two.Derives.pair
  · exact .hyp List.mem_cons_self
  · apply Two.Derives.exNumI (i := 1)
    exact .pair .eqRefl .eqRefl

example : Certified id :=
  ⟨_,copy_total,fun _ _ he => le_of_eq (Eq.symm he)⟩

/-- B can foil equality. An A code cannot see B's opening bit. -/
theorem equality_game (hr : RW) :
    ∃ (G : Family 2) (I : G.Tick → Prop) (h : Arithmetic G) (hc : G.Cut I) (c : Domain I),
      TapeWins hc (Payoff (Two.setEq 0 1) h hc [] []) false c := by
  obtain ⟨G,I,h,hc,_,_,ht,hi⟩ := fixed_fragments (diagonal_Q.mp (replay_equiv.mp hr) 2)
  obtain ⟨b,⟨c,hw⟩,_⟩ := (Two.det_eval h hc [] [] _).mp
    (hi (Two.setEq 0 1) (by decide) [] []).2.2
  cases b with
  | false => exact ⟨G,I,h,hc,c,hw⟩
  | true =>
    have must (x : Domain I) : Reads hc c true x x := by
      obtain ⟨y,hy,_⟩ := tape_total ht hc c x
      rw [hw.1] at hy
      have eq : y = x := (Two.setEq_eval 0 1 h hc [] (y :: x :: [])).mp ((hw.2 x y hy).mpr rfl)
      rwa [eq] at hy
    have e := tape_causal ht hc (must (silent I)) (must (ask (beginning hc))) (beginning hc)
      (by
        intro t ht
        have lt : t < beginning hc := by simpa [visible] using ht
        exact False.elim ((not_lt_of_ge (show beginning hc ≤ t from least _)) lt))
    rw [silent_spec,(ask_spec h.toRich hc _ _).mpr rfl] at e
    contradiction

end Tests

namespace Tests
open Host Product.Family

/-- The numerical registration and feedback tests agree
on the positive instance and on the three-round obstruction above. -/
example (d : ℕ) : ∃ c V, (Host.Format.mk (B := standardBinary) 2 c d).valid 1 V :=
  (certificate_iff (by decide)).mpr (q_one d)

example (d c V : ℕ) : ¬ (Host.Format.mk (B := standardBinary) 6 c d).valid 3 V :=
  fun hv => obstruction d (RWin_of_q (standard_q hv))

example : ∃ d, Arith.Derivable
    (.imp (Arith.certQ d) (Arith.total (ArForm.eq (.var 0) (.var 1)))) :=
  Arith.lower _ copy_total

example : ∃ d, ∀ r, ∃ m, Arith.Derivable
    (Arith.eventuallyAbove m (Arith.bounded d r (ArForm.eq (.var 0) (.var 1)))) :=
  Arith.proof_bound _ copy_total

/-- The calculus cannot prove zero different from zero. -/
example : ¬ Arith.Derivable (.neg (.eq .zero .zero)) := by
  intro hp
  exact hp.sound standardBinary standardLaws (standardScheme standardBinary rfl rfl) rfl

end Tests

namespace Tests
open Host Product.Family

example : ∃ d, PA.Derivable
    (.imp (PA.registration d) (Arith.total (ArForm.eq (.var 0) (.var 1)))) :=
  PA.lower _ copy_total

example : ¬ PA.Derivable (.neg (.eq .zero .zero)) := by
  intro hp
  obtain ⟨h,i⟩ := PA.reduct standardLaws (standardScheme standardBinary rfl rfl)
  exact hp.sound h i rfl

/-- Check the ordinary arithmetic formula at individual horizons. -/
def paWin (d K N : ℕ) : Prop :=
  ∃ c V : ℕ, Arith.Fm.raw standard standardBinary.key
    (Arith.push N (Arith.push c (Arith.push K (fun _ => V))))
    (PA.translate (Arith.valid d (.var 0) (.var 1) (.var 2) (.var 3)))

theorem paWin_iff {d K N : ℕ} (h : K ≤ N) : paWin d K N ↔ q d K N := by
  simp only [paWin,PA.raw_translate standardLaws (standardScheme standardBinary rfl rfl),
    Arith.eval_valid,Arith.Tm.eval,Arith.push]
  exact certificate_iff h

example (d : ℕ) : paWin d 1 2 := (paWin_iff (by decide)).mpr (q_one d)
example (d : ℕ) : ¬ paWin d 3 6 :=
  fun hv => obstruction d (RWin_of_q ((paWin_iff (by decide)).mp hv))

end Tests

namespace Tests
open Host Product.Family

/-- The very same PA formula tests both horizons. -/
def diagonalTest (K N : ℕ) : Prop :=
  Arith.Fm.raw standard standardBinary.key (Arith.push N (fun _ => K)) PA.registrationTest

theorem diagonalTest_iff {K N : ℕ} (h : K ≤ N) : diagonalTest K N ↔ q K K N :=
  (PA.registrationTest_standard (Arith.push N (fun _ => K)) h).trans
    (Verifier.qTest_iff _ _ _)

example : diagonalTest 1 2 := (diagonalTest_iff (by decide)).mpr (q_one 1)
example : ¬ diagonalTest 3 6 :=
  fun ht => obstruction 3 (RWin_of_q ((diagonalTest_iff (by decide)).mp ht))

example : PA.Derivable (.imp PA.registrationAll
    (Arith.total (ArForm.eq (.var 0) (.var 1)))) :=
  PA.uniform_lower _ copy_total

example : PA.Derivable (.imp PA.registrationOften
    (Arith.total (ArForm.eq (.var 0) (.var 1)))) :=
  PA.often_lower _ copy_total

example : ∃ m, PA.Derivable (PA.translate (Arith.eventuallyAbove m
    (Arith.Uniform.bound 2 3 (ArForm.eq (.var 0) (.var 1))))) :=
  PA.uniform_bound _ copy_total 2 3

end Tests

namespace Tests
open Host Product.Family

/-- Test the pure arithmetic feedback formula at unchanged horizons. -/
def feedbackTest (K N : ℕ) : Prop :=
  Arith.Fm.raw standard standardBinary.key (Arith.push N (fun _ => K)) PA.feedbackTest

theorem feedbackTest_iff {K N : ℕ} (h : K ≤ N) : feedbackTest K N ↔ RWin K K N :=
  (PA.feedbackTest_standard (Arith.push N (fun _ => K)) h).trans
    (Verifier.rwTest_iff _ _ _)

example : feedbackTest 1 2 := (feedbackTest_iff (by decide)).mpr (RWin_of_q (q_one 1))
example : ¬ feedbackTest 3 6 := fun h => obstruction 3 ((feedbackTest_iff (by decide)).mp h)

example : PA.Derivable (.imp PA.diagonal
    (Arith.total (ArForm.eq (.var 0) (.var 1)))) :=
  PA.diagonal_lower _ copy_total

example : PA.Derivable (.imp PA.feedback
    (Arith.total (ArForm.eq (.var 0) (.var 1)))) :=
  PA.feedback_lower _ copy_total

example : PA.Derivable (.imp PA.feedbackOften
    (Arith.total (ArForm.eq (.var 0) (.var 1)))) :=
  PA.feedbackOften_lower _ copy_total

example : ∃ m, PA.Derivable (PA.translate (Arith.eventuallyAbove m
    (Arith.Relay.bound 2 3 (ArForm.eq (.var 0) (.var 1))))) :=
  PA.feedback_bound _ copy_total 2 3

end Tests

namespace Tests
open Host Logic Product.Family

/-- A code cannot be unequal to itself. This example exercises both
existential eliminations in the source and the unary PA conclusion. -/
def impossible : ArForm := .neg (.eq (.var 0) (.var 0))

theorem no_impossible : Two.Provable Theory (Two.noCode impossible) := by
  let e : Two := .exNum (.conj (.eq 0 2) (.eq 0 2))
  let p : Two := .conj (.isZero 0) e.neg
  change Two.Derives Theory [] p.exNum.exNum.neg
  apply Two.Derives.negI (q := .eq 0 0)
  · exact .eqRefl
  apply Two.Derives.exNumE (p := p.exNum) (.hyp List.mem_cons_self)
  apply Two.Derives.exNumE (p := p) (.hyp List.mem_cons_self)
  apply Two.Derives.negI (q := e)
  · apply Two.Derives.exNumI (i := 1)
    exact .pair .eqRefl .eqRefl
  exact Two.Derives.right (p := .isZero 0) (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))

example : PA.Derivable (.imp PA.feedback (Arith.Relay.noCode impossible)) :=
  PA.feedback_noCode _ no_impossible

example : ∃ m, PA.Derivable (PA.translate (Arith.eventuallyAbove m
    (Arith.Relay.exclude 2 impossible))) :=
  PA.feedback_exclusion _ no_impossible 2

end Tests

namespace Tests
open Host Product.Family Refutation

/-- A successful feedback game may change its depth with the budget. -/
example : ∃ d, PA.Derivable (.imp (PA.feedbackAt false d)
    (Arith.total (ArForm.eq (.var 0) (.var 1)))) := by
  obtain ⟨d,hd⟩ := proof_depth copy_total
  exact ⟨d,PA.feedbackAt_lower hd false⟩

/-- Actual two-sorted proof, then an actual PA derivability statement. -/
example : PA.Derivable (.imp PA.feedback (consistency zeroRule)) :=
  (of_invariant zero_invariant).lower

example : ∃ d, PA.Derivable (.imp (PA.feedbackAt true (max d 50)) (consistency zeroRule)) := by
  obtain ⟨d,hd⟩ := proof_depth zero_invariant
  exact ⟨d,PA.feedbackAt_noCode (exclude_at hd) true⟩

open Hilbert

/-- With falsity listed, line one can follow the dummy line.
The empty list rejects that same tape. -/
example : checkTape (localRule (catalog [.bot])) 6 2 1 = true := by decide
example : checkTape (localRule (catalog [])) 6 2 1 = false := by decide

example : (Schemas.separation.test).sat natOps
    [(Schemas.separation.fill (.mem 0 1)).code] :=
  Schemas.separation.adequate.1 _ ⟨_,rfl⟩

example : (Sets.axioms []).sat natOps [(Schemas.collection.fill (.eq 0 1)).code] :=
  (Sets.adequate []).1 _ (.inl (.inr ⟨_,rfl⟩))

example (ρ : ℕ → ℕ) :
    Arith.Fm.raw standard standardBinary.key ρ (Sets.consistency (catalog []) []) ↔
    ¬ Proof (Sets.system (fun f => f ∈ []) []) Infer .bot :=
  Sets.standard_consistency (catalog_recognizes []).adequate [] ρ

end Tests

namespace Tests
open Host Refutation Refutation.Hilbert

/-- Replacing x₀ by x₁ under ∀x₁ captures the replacement.
A different variable is admissible under the same binder. -/
example : ¬ Fol.FreeFor 0 1 (.all 1 (.mem 0 1)) := by
  simp [Fol.FreeFor,Fol.Fresh]

example : Proof (Extend Fol.Axiom) Infer
    (.imp (.all 0 (.all 1 (.mem 0 1))) (.all 1 (.mem 2 1))) :=
  Fol.instantiate (i := 0) (j := 2) (a := .all 1 (.mem 0 1))
    (.inr (.inr ⟨by decide,trivial⟩))

example (i : ℕ) : Fol.Fresh i W.sentence := W.sentence_closed i

/-- Inconsistent nonlogical axioms cannot be encoded even if we do
not require the membership structure to be externally well founded. -/
example : ¬ standard.ambient.eval (Coded.model (catalog [.bot])) [] [] := by
  rw [Coded.standard_iff (catalog_recognizes [.bot]).adequate]
  rintro ⟨R,h⟩
  exact h .bot List.mem_cons_self (fun _ => 0)

example (h : W.KWmodels) : PA.Derivable (.imp PA.feedback W.conW) :=
  W.lower_of_models h

example (h : W.KW) (wins : RW) : W.countable_model :=
  W.model_of_RW (Source.of_provable h) wins

example (ρ : ℕ → ℕ) : Arith.Fm.raw standard standardBinary.key ρ W.conW ↔
    ¬ Proof (fun f => Fol.Textbook f ∨ Sets.nonlogical [W.sentence] f) Infer .bot :=
  W.conW_standard ρ
end Tests
