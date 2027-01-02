module

public import Cardinals.Triples.UniformOmegaCode

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Cardinals.Triples.Reflection Cardinals.Omega

namespace Cardinals.Triples.UniformOmega
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {n m k : ℕ}

theorem subst_quote (φ : SetTheorySemisentence n) (w : Fin n → ClosedSemiterm ℒₛₑₜ m) :
    (⌜Rew.subst w ▹ φ⌝ : V) =
      subst ℒₛₑₜ (SemitermVec.val (fun j => (⌜w j⌝ : Bootstrapping.Semiterm V ℒₛₑₜ m))) ⌜φ⌝ := by
  change (⌜φ ⇜ w⌝ : V) = _
  rw [Sentence.quote_def, Rewriting.emb_subst_eq_subst_emb]
  exact congrArg Bootstrapping.Semiformula.val
    (Semiformula.typed_quote_substs (fun i => Rew.emb (w i))
      (Rewriting.emb φ : SetTheorySemiproposition n))

theorem argument_quote (d : ℕ) (i : Fin m) (f : Fin n → Fin m)
    (h : ∀ j, (f j).val = j.val + d) (φ : SetTheorySemisentence (n+1)) :
    argument d i.val (n : V) ⌜φ⌝ = ⌜Rew.subst (#i :> fun j => #(f j)) ▹ φ⌝ := by
  rw [subst_quote, argument, slots, offset_val (L := ℒₛₑₜ) d f h]
  rfl

private theorem imply_quote (φ ψ : SetTheorySemisentence n) :
    (⌜φ 🡒 ψ⌝ : V) = imp ℒₛₑₜ ⌜φ⌝ ⌜ψ⌝ :=
  congrArg Bootstrapping.Semiformula.val (LCWQIsoGödelQuote.imply φ ψ)

private theorem op_quote (o : Semiformula.Operator ℒₛₑₜ k)
    (w : Fin k → ClosedSemiterm ℒₛₑₜ m) :
    (⌜o.operator w⌝ : V) =
      subst ℒₛₑₜ (SemitermVec.val (fun j => (⌜w j⌝ : Bootstrapping.Semiterm V ℒₛₑₜ m)))
        ⌜(Rewriting.emb o.sentence : SetTheorySemisentence k)⌝ :=
  subst_quote _ _

private theorem pair_quote (d : ℕ) (f : Fin n → Fin (m+2))
    (h : ∀ j, (f j).val = j.val + d)
    (p : Fin 2 → SetTheorySemisentence (n+1)) (q : SetTheorySemisentence (m+2)) :
    bindPair (premises d (n : V) ⌜p 0⌝ ⌜p 1⌝) ⌜q⌝ =
      ⌜(∀¹^[2] ((Matrix.conj fun i : Fin 2 =>
        translation.domain.operator ![#(i.addCast m)] ⋏
          Rew.subst (#(i.addCast m) :> fun j => #(f j)) ▹ p i) 🡒 q) : SetTheorySemisentence m)⌝ := by
  let c (i : Fin 2) : SetTheorySemisentence (m+2) :=
    translation.domain.operator ![#(i.addCast m)] ⋏
      Rew.subst (#(i.addCast m) :> fun j => #(f j)) ▹ p i
  have e (i : Fin 2) :
      (⌜c i⌝ : V) = ⌜(translation.domain.operator ![#(i.addCast m)] :
        SetTheorySemisentence (m+2))⌝ ^⋏ argument d i.val (n : V) ⌜p i⌝ := by
    rw [show i.val = (i.addCast m).val from rfl, argument_quote d (i.addCast m) f h]
    rfl
  change _ = (⌜(∀¹ ∀¹ ((c 0 ⋏ (c 1 ⋏ ⊤)) 🡒 q) : SetTheorySemisentence m)⌝ : V)
  rw [Sentence.quote_all, Sentence.quote_all, imply_quote, Sentence.quote_and,
    Sentence.quote_and (c 1) ⊤, Sentence.quote_verum, e 0, e 1]
  simp only [bindPair, premises, dom0, dom1, op_quote]
  rfl

private theorem null_quote (f : (ℒₒᵣ).Func 0) (v : Fin 0 → ClosedSemiterm ℒₒᵣ n) :
    (⌜constant f⌝ : V) = ⌜translation.varEqual (.func f v)⌝ := by
  simp only [constant, DirectTranslation.varEqual, allItr_zero, Matrix.conj_nil,
    imply_quote, op_quote, Sentence.quote_verum]
  rfl

private theorem binary_quote (f : (ℒₒᵣ).Func 2) (v : Fin 2 → ClosedSemiterm ℒₒᵣ n) :
    bindPair (premises 3 (n : V) ⌜translation.varEqual (v 0)⌝ ⌜translation.varEqual (v 1)⌝)
      ⌜operation f⌝ = ⌜translation.varEqual (.func f v)⌝ := by
  let q : SetTheorySemisentence (n+1+2) := (translation.func f).operator
    (#((0 : Fin (n+1)).addNat 2) :> fun i => #(i.addCast (n+1)))
  have e : (⌜operation f⌝ : V) = ⌜q⌝ := by
    simp only [operation, q, op_quote]
    rfl
  rw [e]
  exact pair_quote 3 (fun j : Fin n => (j.addNat 1).addNat 2) (fun _ => rfl)
    (fun i => translation.varEqual (v i)) q

private theorem first_arg (v : Fin 2 → ClosedSemiterm ℒₒᵣ n) :
    (SemitermVec.val fun i => (⌜v i⌝ : Bootstrapping.Semiterm V ℒₒᵣ n)).[0] =
      (⌜v 0⌝ : V) := by
  rw [SemitermVec.val_succ, nth_adjoin_zero]
  rfl

private theorem second_arg (v : Fin 2 → ClosedSemiterm ℒₒᵣ n) :
    (SemitermVec.val fun i => (⌜v i⌝ : Bootstrapping.Semiterm V ℒₒᵣ n)).[1] =
      (⌜v 1⌝ : V) := by
  rw [SemitermVec.val_succ, nth_adjoin_one, SemitermVec.val_succ, nth_adjoin_zero]
  rfl

theorem term_quote (t : ClosedSemiterm ℒₒᵣ n) :
    term (n : V) ⌜t⌝ = ⌜translation.varEqual t⌝ := by
  induction t with
  | bvar i =>
    rw [Semiterm.empty_quote_bvar, term_bvar, ← Nat.cast_succ]
    rfl
  | fvar i => exact Empty.elim i
  | @func k f v ih =>
    change term (n : V) (^func (k : V) ⌜f⌝
      (SemitermVec.val fun i => (⌜v i⌝ : Bootstrapping.Semiterm V ℒₒᵣ n))) = _
    have hf := codeIn_func_quote (V := V) (L := ℒₒᵣ) f
    have hv := SemitermVec.isUTermVec (fun i => (⌜v i⌝ : Bootstrapping.Semiterm V ℒₒᵣ n))
    cases f
    all_goals simp only [Nat.cast_zero, Nat.cast_ofNat] at hf hv ⊢
    · rw [term_nullary _ hf hv, ite_eq_left (by rfl)]
      exact null_quote _ _
    · rw [term_nullary _ hf hv, ite_eq_right (by change ((1 : ℕ) : V) ≠ 0; simp)]
      exact null_quote _ _
    all_goals
      rw [term_binary _ hf hv]
      rw [first_arg v, second_arg v]
      rw [ih 0, ih 1, binary]
    · rw [ite_eq_left (by rfl)]
      exact binary_quote _ _
    · rw [ite_eq_right (by change ((1 : ℕ) : V) ≠ 0; simp)]
      exact binary_quote _ _

private theorem rel_quote (r : (ℒₒᵣ).Rel 2) (v : Fin 2 → ClosedSemiterm ℒₒᵣ n) :
    bindPair (premises 2 (n : V) ⌜translation.varEqual (v 0)⌝ ⌜translation.varEqual (v 1)⌝)
      ⌜relation r⌝ = ⌜translation.translateRel r v⌝ := by
  let q : SetTheorySemisentence (n+2) :=
    (translation.rel r).operator (fun i => #(i.addCast n))
  have e : (⌜relation r⌝ : V) = ⌜q⌝ := by
    simp only [relation, q, op_quote]
    rfl
  rw [e]
  exact pair_quote 2 (fun j : Fin n => j.addNat 2) (fun _ => rfl)
    (fun i => translation.varEqual (v i)) q

theorem atomic_quote (r : (ℒₒᵣ).Rel k) (v : Fin k → ClosedSemiterm ℒₒᵣ n) :
    atomicCode (n : V) ⌜r⌝
      (SemitermVec.val fun i => (⌜v i⌝ : Bootstrapping.Semiterm V ℒₒᵣ n)) =
      ⌜translation.translateRel r v⌝ := by
  cases r
  all_goals
    unfold atomicCode
    rw [first_arg v, second_arg v]
    rw [term_quote, term_quote]
  · rw [ite_eq_left (by rfl)]
    exact rel_quote _ _
  · rw [ite_eq_right (by change ((1 : ℕ) : V) ≠ 0; simp)]
    exact rel_quote _ _

private theorem guard_quote (n : ℕ) :
    (⌜(translation.domain.operator ![#0] : SetTheorySemisentence (n+1))⌝ : V) =
      ⌜dom0⌝ := by
  simp only [dom0, op_quote]
  rfl

theorem direct_quote (φ : ArithmeticSemisentence n) :
    direct (n : V) ⌜φ⌝ = ⌜translation.translate φ⌝ := by
  induction φ using Semiformula.rec' with
  | @hrel n k r v =>
    change direct (n : V) (^rel (k : V) ⌜r⌝
      (SemitermVec.val fun i => (⌜v i⌝ : Bootstrapping.Semiterm V ℒₒᵣ n))) = _
    rw [direct_rel _ (codeIn_rel_quote r) (SemitermVec.isUTermVec _)]
    exact atomic_quote _ _
  | @hnrel n k r v =>
    change direct (n : V) (^nrel (k : V) ⌜r⌝
      (SemitermVec.val fun i => (⌜v i⌝ : Bootstrapping.Semiterm V ℒₒᵣ n))) = _
    rw [direct_nrel _ (codeIn_rel_quote r) (SemitermVec.isUTermVec _), atomic_quote]
    exact (congrArg Bootstrapping.Semiformula.val
      (LCWQIsoGödelQuote.neg (translation.translateRel r v))).symm
  | hverum => exact direct_verum _
  | hfalsum => exact direct_falsum _
  | hand p q ih jh =>
    rw [Sentence.quote_and, direct_and _ (Sentence.quote_isUFormula p)
      (Sentence.quote_isUFormula q), ih, jh]
    rfl
  | hor p q ih jh =>
    rw [Sentence.quote_or, direct_or _ (Sentence.quote_isUFormula p)
      (Sentence.quote_isUFormula q), ih, jh]
    rfl
  | hall p ih =>
    rw [Sentence.quote_all, direct_all _ (Sentence.quote_isUFormula p),
      DirectTranslation.translate_all, DirectTranslation.fal, ball, Sentence.quote_all,
      imply_quote, guard_quote, ← Nat.cast_succ, ih]
  | hexs p ih =>
    rw [Sentence.quote_ex, direct_ex _ (Sentence.quote_isUFormula p),
      DirectTranslation.translate_ex, DirectTranslation.exs, bexs, Sentence.quote_ex,
      Sentence.quote_and, guard_quote, ← Nat.cast_succ, ih]

end Cardinals.Triples.UniformOmega
end
