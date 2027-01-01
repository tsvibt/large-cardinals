module
public import Replay.FolTest

@[expose] public section

/-! Validate the bounded logical axiom test using atomic interpretation
and updates of assignments. The argument for arbitrary model numbers
does not use induction on a nonstandard formula or proof. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Fol
open Product.Family Host

variable {D : Type}

theorem models (R : D → D → Prop) : Models R Axiom := by
  intro f hf s
  cases hf <;> simp only [Form.eval]
  · tauto
  · intro h all x
    apply h x
    intro y
    have e : ∀ i, assign (assign s i x) i y = assign s i y := by
      intro i
      funext j
      by_cases hj : j = i <;> simp [assign,hj]
    rw [e]
    exact all y
  · rename_i i j a
    intro h
    have he : assign s i (s j) i = assign s i (s j) j := by simp [assign]
    have es : assign (assign s i (s j)) i (s i) = s := by
      funext k
      by_cases e : k = i <;> simp [assign,e]
    simpa only [es] using h (s j) he (s i)
  · exact fun h g => h.symm.trans g
  · exact fun h g => h ▸ g
  · exact fun h g => h ▸ g
  · exact False.elim
  · rename_i i j k hj hk
    simp [assign,hj,hk]
    exact fun p _ => p
  · rename_i i j k hj hk
    simp [assign,hj,hk]
    exact fun p _ => p
  · rename_i i j a
    intro h x y
    by_cases e : i = j
    · subst i
      exact h x y
    have es : assign (assign s j x) i y = assign (assign s i y) j x := by
      funext k
      by_cases ek : k = i
      · simp [assign,ek,e]
      simp [assign,ek]
    rw [es]
    exact h y x
  · rename_i i a b
    intro h g p x ha
    have es : assign (assign s i x) i (s i) = s := by
      funext k
      by_cases e : k = i <;> simp [assign,e]
    exact g (p (by simpa only [es] using h x ha (s i))) x

/-- The complete calculus is sound on ordinary structures, including
when the extra axioms have free parameters. -/
theorem models_system {R : D → D → Prop} {A : Form → Prop} (h : Models R A) :
    Models R (Extend (fun f => Axiom f ∨ A f)) := by
  intro f hf s
  cases hf with
  | base p => exact p.elim (fun q => models R _ q _) (fun q => h _ q _)
  | specialize i a =>
    intro p
    have ht : assign s i (s i) = s := by
      funext j
      by_cases e : j = i <;> simp [assign,e]
    exact ht ▸ p (s i)
  | _ => simp only [Form.eval]; tauto

variable {X S : Type} [LinearOrder X] {M : Model X S} {v e : S} {ax : ArForm}

/-- Scheme parameters include *all* internal numbers, even those with
no corresponding standard formula. The truth table may use several
indices for the same assignment. Edges include all such indices. -/
theorem valid (h : Truth M v e ax) (σ : X → X → D) (R : D → D → Prop)
    (ed : ∀ w i u, edge M e w i u ↔ ∀ j, j ≠ i → σ u j = σ w j)
    (onto : ∀ w i x, ∃ u, edge M e w i u ∧ σ u i = x)
    (eq : ∀ i j w, truth M v (pack M.ops (pack M.ops i j) (M.ops.next M.ops.base)) w ↔
      σ w i = σ w j)
    (mem : ∀ i j w, truth M v
      (pack M.ops (pack M.ops i j) (M.ops.next (M.ops.next M.ops.base))) w ↔ R (σ w i) (σ w j))
    (a : X) (ha : test.sat M.ops [a]) (w : X) : truth M v a w := by
  have rev {w i u} (p : edge M e w i u) : edge M e u i w :=
    (ed _ _ _).mpr fun j hj => ((ed _ _ _).mp p j hj).symm
  simp only [test,disj_sat,Pattern.test_sat,guarded_sat] at ha
  rcases ha with ⟨l,_,rfl⟩|⟨l,_,rfl⟩|⟨l,_,rfl⟩|⟨l,_,rfl⟩|⟨l,_,rfl⟩|⟨l,_,rfl⟩|⟨l,_,rfl⟩|
    ⟨l,_,hj,hk,rfl⟩|⟨l,_,hj,hk,rfl⟩|⟨l,_,rfl⟩|⟨l,_,rfl⟩
  all_goals simp only [contra,quantified,existsEq,eqTrans,left,right,freshBot,freshEq,freshMem,
    commute,propagate,Pattern.number,h.impl,h.all,eq,mem,h.reject]
  · tauto
  · intro t g u hu
    apply t u hu
    intro z hz
    apply g
    exact (ed _ _ _).mpr fun j hj =>
      ((ed _ _ _).mp hz j hj).trans ((ed _ _ _).mp hu j hj)
  · intro p
    obtain ⟨u,hu,he⟩ := onto w (l 0) (σ w (l 1))
    apply p u hu _ w (rev hu)
    by_cases d : l 1 = l 0
    · rw [d]
    exact he.trans ((ed _ _ _).mp hu _ d).symm
  · exact fun p q => p.symm.trans q
  · exact fun p q => p ▸ q
  · exact fun p q => p ▸ q
  · exact False.elim
  · intro p u hu
    rw [(ed _ _ _).mp hu _ hj,(ed _ _ _).mp hu _ hk]
    exact p
  · intro p u hu
    rw [(ed _ _ _).mp hu _ hj,(ed _ _ _).mp hu _ hk]
    exact p
  · intro p u hu z hz
    by_cases d : l 1 = l 0
    · rw [d] at p hu
      exact p u hu z hz
    obtain ⟨r,hr,he⟩ := onto w (l 0) (σ z (l 0))
    apply p r hr z
    apply (ed _ _ _).mpr
    intro j hj
    by_cases dj : j = l 0
    · rw [dj,he]
    rw [(ed _ _ _).mp hz _ dj,(ed _ _ _).mp hu _ hj,(ed _ _ _).mp hr _ dj]
  exact fun p q f u hu g => q (f (p u hu g w (rev hu))) u hu

end Replay.Refutation.Hilbert.Fol
