module
public import ReplaySteel.HilbertExtension

@[expose] public section
/-! The canonical model, with no restriction to closed extra axioms. -/
open Replay.Refutation Replay.Refutation.Hilbert Replay.Refutation.Hilbert.Fol
namespace ReplaySteel.Henkin

variable {D : Type} {A P : Form → Prop} {a : Form} {i j : ℕ}

theorem eval_agree (R : D → D → Prop) {s t : ℕ → D}
    (h : ∀ i, i < width a → s i = t i) : a.eval R s ↔ a.eval R t := by
  induction a generalizing s t with
  | bot => rfl
  | eq i j | mem i j =>
    simp only [width] at h
    rw [Form.eval,Form.eval,h i (by omega),h j (by omega)]
  | imp a b p q =>
    simp only [width] at h
    exact imp_congr (p fun i hi => h i (by omega)) (q fun i hi => h i (by omega))
  | all i a p =>
    simp only [width] at h
    refine forall_congr' fun x => p (s := assign s i x) (t := assign t i x) ?_
    intro k hk
    simp only [assign,h k (by omega)]

theorem eval_subst (R : D → D → Prop) (s : ℕ → D) (h : width a ≤ j) :
    (subst i j a).eval R s ↔ a.eval R (assign s i (s j)) := by
  have e (s : ℕ → D) (k : ℕ) : s (replace i j k) = assign s i (s j) k := by
    by_cases d : k = i <;> simp [replace,assign,d]
  induction a generalizing s with
  | bot => rfl
  | eq | mem => simp only [subst,Form.eval,e]
  | imp a b p q => exact imp_congr (p _ (Nat.max_le.mp h).1) (q _ (Nat.max_le.mp h).2)
  | all k a p =>
    simp only [width] at h
    rw [subst]
    by_cases d : k = i
    · rw [ite_eq_left d,Form.eval,Form.eval]
      subst k
      refine forall_congr' fun x => ?_
      have u : assign (assign s i (s j)) i x = assign s i x := by
        funext l
        by_cases hl : l = i <;> simp [assign,hl]
      rw [u]
    rw [ite_eq_right d,Form.eval,Form.eval]
    refine forall_congr' fun x => (p _ (by omega)).trans ?_
    have u : assign (assign s k x) i (assign s k x j) = assign (assign s i (s j)) k x := by
      funext l
      have ne : j ≠ k := by omega
      by_cases hl : l = i
      · simp [assign,hl,ne,Ne.symm d]
      simp [assign,hl]
    rw [u]

def depth : Form → ℕ
  | .bot | .eq .. | .mem .. => 0
  | .imp a b => max (depth a) (depth b) + 1
  | .all _ a => depth a + 1

theorem depth_subst (i j : ℕ) (a : Form) : depth (subst i j a) = depth a := by
  induction a with
  | bot | eq | mem => rfl
  | imp _ _ p q => simp only [subst,depth,p,q]
  | all _ _ p => rw [subst]; split <;> simp only [depth,p]

namespace Complete
variable (H : Complete A P)
include H

theorem ax (h : Axiom a) : P a := H.global (.given (.base (.inl h)))

theorem symm (e : P (.eq i j)) : P (.eq j i) :=
  H.mp (H.mp (H.ax (.eq i j i)) e) (H.logic (.reflexive i))

def names : Setoid ℕ where
  r i j := P (.eq i j)
  iseqv := ⟨fun i => H.logic (.reflexive i),fun h => H.symm h,
    fun {i j k} h g => H.mp (H.mp (H.ax (.eq j i k)) (H.symm h)) g⟩

abbrev Domain := Quotient H.names

def name (i : ℕ) : H.Domain := Quotient.mk H.names i

theorem name_eq : H.name i = H.name j ↔ P (.eq i j) :=
  by
    change Quotient.mk H.names i = Quotient.mk H.names j ↔ H.names.r i j
    exact ⟨Quotient.exact,fun e => Quotient.sound e⟩

theorem mem_transport {k l : ℕ} (e : P (.eq i j)) (d : P (.eq k l)) (m : P (.mem i k)) :
    P (.mem j l) :=
  H.mp (H.mp (H.ax (.right k l j)) d) (H.mp (H.mp (H.ax (.left i j k)) e) m)

def relation : H.Domain → H.Domain → Prop :=
  Quotient.lift₂ (fun i k => P (.mem i k))
    (fun _ _ _ _ e d => propext ⟨H.mem_transport e d,H.mem_transport (H.symm e) (H.symm d)⟩)

theorem truth (a : Form) : a.eval H.relation H.name ↔ P a := by
  suffices ∀ n b, depth b < n → (b.eval H.relation H.name ↔ P b) from
    this (depth a + 1) a (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro b hb; omega
  | succ n ih =>
    intro b hb
    cases b with
    | bot => exact iff_of_false id H.reject
    | eq i j => exact H.name_eq
    | mem i j => rfl
    | imp a b =>
      simp only [depth] at hb
      exact (imp_congr (ih a (by omega)) (ih b (by omega))).trans H.imp_iff.symm
    | all i a =>
      simp only [depth] at hb
      have inst (j : ℕ) (hj : width a ≤ j) :
          a.eval H.relation (assign H.name i (H.name j)) ↔ P (subst i j a) :=
        (eval_subst H.relation H.name hj).symm.trans (ih _ (by rw [depth_subst]; omega))
      rw [Form.eval]
      constructor
      · intro hall
        apply Classical.byContradiction
        intro neg
        obtain ⟨j,hj,c⟩ := H.counter i a neg
        exact c ((inst j (Nat.max_le.mp hj).2).1 (hall _))
      intro p x
      obtain ⟨k,rfl⟩ := Quotient.exists_rep x
      obtain ⟨j,hj,e⟩ := H.high_name k (width a)
      change a.eval H.relation (assign H.name i (H.name k))
      rw [← H.name_eq.mpr e,inst j hj]
      exact H.mp (H.logic (.instantiate _ _ _ (rename_back hj).1)) p

/-- Generalize over the finite support of each global theorem before
applying the truth lemma. This includes formulas with free parameters. -/
theorem models : Models H.relation A := by
  intro f hf s
  let mix (n i : ℕ) := if i < n then s i else H.name i
  have valid (n : ℕ) (b : Form) (p : Global A b) : b.eval H.relation (mix n) := by
    induction n generalizing b with
    | zero =>
      have e : mix 0 = H.name := by funext i; simp [mix]
      rw [e]
      exact (H.truth b).2 (H.global p)
    | succ n ih =>
      have t := ih (.all n b) (.apply p p (.gen _ _))
      have e : mix (n+1) = assign (mix n) n (s n) := by
        funext i
        by_cases hi : i = n
        · simp [mix,assign,hi]
        simp only [mix,assign,ite_eq_right hi,show (i < n+1) ↔ (i < n) by omega]
      rw [e]
      exact t (s n)
  exact (eval_agree H.relation (a := f) (s := mix (width f)) (t := s)
    (fun i hi => by simp [mix,hi])).1 (valid _ _ (.given (.base (.inr hf))))

end Complete
end ReplaySteel.Henkin

namespace ReplaySteel.Henkin

/-- Only nonempty small structures are needed, because the domain
constructed above is a quotient of the variable names. -/
theorem completeness {A : Form → Prop} {a : Form}
    (h : ∀ (D : Type) [Nonempty D] (R : D → D → Prop), Models R A → ∀ s, a.eval R s) :
    Global A a := by
  apply Classical.byContradiction
  intro ng
  have c : Cons A [.imp a .bot] := deny fun p => ng p.close
  obtain ⟨P,H,t⟩ := extend_context c decode (fun f => ⟨f.code,decode_code f⟩)
  have : Nonempty H.Domain := ⟨H.name 0⟩
  exact H.reject (H.mp (t _ (.head _)) ((H.truth a).1 (h _ _ H.models _)))

end ReplaySteel.Henkin
