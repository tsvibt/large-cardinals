module

public import Cardinals.Triples.ExtensionLower

/-!
# Relativizing standard formulas to the set coding an elementary range
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.CodedPair
variable {U W : Type} [SetStructure U] [SetStructure W] {j : U → W} {w : W} {n : ℕ}

def guard (n : ℕ) : SetTheorySemisentence (n + 1 + 1) :=
  op(∈).operator ![.bvar 0,.bvar (Fin.last (n+1))]

theorem guard_iff (e : Fin (n+1) → W) (x : W) :
    (W ⊧/(x :> e) (guard n)) ↔ x ∈ e (Fin.last n) := by
  change (x :> e) 0 ∈ (x :> e) (Fin.last n).succ ↔ _
  simp

/-- Keep the original parameters in place and reserve the last slot
for the set to which all quantifiers are restricted. -/
def within {n : ℕ} : SetTheorySemisentence n → SetTheorySemisentence (n+1)
  | .rel r v => Rew.castLE (Nat.le_succ n) ▹ Semiformula.rel r v
  | .nrel r v => Rew.castLE (Nat.le_succ n) ▹ Semiformula.nrel r v
  | ⊤ => ⊤
  | ⊥ => ⊥
  | p ⋏ q => within p ⋏ within q
  | p ⋎ q => within p ⋎ within q
  | ∀¹ p => ∀¹[guard n] within p
  | ∃¹ p => ∃¹[guard n] within p

structure Names (j : U → W) (w : W) (e : Fin n → U) (t : Fin (n+1) → W) : Prop where
  args : ∀ i, t (Fin.castSucc i) = j (e i)
  endpt : t (Fin.last n) = w

omit [SetStructure U] [SetStructure W] in
theorem Names.push {e : Fin n → U} {t : Fin (n+1) → W}
    (h : Names j w e t) (x : U) : Names j w (x :> e) (j x :> t) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change (j x :> t) i.castSucc.succ = j ((x :> e) i.succ)
      simpa using h.args i
  change (j x :> t) (Fin.last n).succ = w
  simpa using h.endpt

theorem lifted (a : CodedPair j w) (φ : SetTheorySemisentence n)
    {e : Fin n → U} {t : Fin (n+1) → W} (h : Names j w e t) :
    (U ⊧/e φ) ↔ (W ⊧/t (Rew.castLE (Nat.le_succ n) ▹ φ)) := by
  have eq : (fun i : Fin n => t (i.castLE (Nat.le_succ n))) = j ∘ e :=
    funext h.args
  exact (a.elementary φ e).trans ((Semiformula.eval_castLE (b₂ := t) (f := Empty.elim)
    (Nat.le_succ n) φ).trans (by rw [eq])).symm

theorem range_iff (inj : Function.Injective j) (mem : ∀ x y, x ∈ y ↔ j x ∈ j y)
    (code : ∀ v, v ∈ w ↔ ∃ u, j u = v) (φ : SetTheorySemisentence n)
    {e : Fin n → U} {t : Fin (n+1) → W} (h : Names j w e t) :
    (U ⊧/e φ) ↔ (W ⊧/t (within φ)) := by
  have term {n} {e : Fin n → U} (p : ClosedSemiterm ℒₛₑₜ n) :
      p.val (j ∘ e) Empty.elim = j (p.val e Empty.elim) := by
    cases p with
    | bvar i => rfl
    | fvar i => exact Empty.elim i
    | func f _ => exact Empty.elim f
  have atom {n} {e : Fin n → U} {t : Fin (n+1) → W}
      (a : Names j w e t) (p : SetTheorySemisentence n) :
      (W ⊧/t (Rew.castLE (Nat.le_succ n) ▹ p)) ↔ (W ⊧/(j ∘ e) p) := by
    have eq : (fun i : Fin n => t (i.castLE (Nat.le_succ n))) = j ∘ e :=
      funext a.args
    exact (Semiformula.eval_castLE (b₂ := t) (f := Empty.elim) (Nat.le_succ n) p).trans
      (by rw [eq])
  induction φ using Semiformula.rec' with
  | hrel r v =>
    refine Iff.trans ?_ (atom h (.rel r v)).symm
    cases r with
    | eq =>
      change (v 0).val e Empty.elim = (v 1).val e Empty.elim ↔
        (v 0).val (j ∘ e) Empty.elim = (v 1).val (j ∘ e) Empty.elim
      rw [term,term,inj.eq_iff]
    | mem =>
      change (v 0).val e Empty.elim ∈ (v 1).val e Empty.elim ↔
        (v 0).val (j ∘ e) Empty.elim ∈ (v 1).val (j ∘ e) Empty.elim
      rw [term,term,← mem]
  | hnrel r v =>
    refine Iff.trans ?_ (atom h (.nrel r v)).symm
    cases r with
    | eq =>
      change (v 0).val e Empty.elim ≠ (v 1).val e Empty.elim ↔
        (v 0).val (j ∘ e) Empty.elim ≠ (v 1).val (j ∘ e) Empty.elim
      rw [term,term,inj.ne_iff]
    | mem =>
      change (v 0).val e Empty.elim ∉ (v 1).val e Empty.elim ↔
        (v 0).val (j ∘ e) Empty.elim ∉ (v 1).val (j ∘ e) Empty.elim
      rw [term,term]
      exact not_congr (mem _ _)
  | hverum => simp [within]
  | hfalsum => simp [within]
  | hand p q ih ig => exact and_congr (ih h) (ig h)
  | hor p q ih ig => exact or_congr (ih h) (ig h)
  | hall p ih =>
    change (∀ x : U, U ⊧/(x :> e) p) ↔ W ⊧/t (∀¹[guard _] (within p))
    refine Iff.trans ?_ (Semiformula.eval_ball (b := t) (f := Empty.elim)).symm
    constructor
    · intro all y hy
      rw [guard_iff,h.endpt,code] at hy
      obtain ⟨x,rfl⟩ := hy
      exact (ih (h.push x)).mp (all x)
    intro all x
    exact (ih (h.push x)).mpr (all (j x) ((guard_iff t _).mpr (by rw [h.endpt,code]; exact ⟨x,rfl⟩)))
  | hexs p ih =>
    change (∃ x : U, U ⊧/(x :> e) p) ↔ (∃ y : W, (W ⊧/(y :> t) (guard _)) ∧ (W ⊧/(y :> t) (within p)))
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨j x,(guard_iff t _).mpr (by rw [h.endpt,code]; exact ⟨x,rfl⟩),(ih (h.push x)).mp hx⟩
    rintro ⟨y,hy,hit⟩
    rw [guard_iff,h.endpt,code] at hy
    obtain ⟨x,rfl⟩ := hy
    exact ⟨x,(ih (h.push x)).mpr hit⟩

theorem within_iff (a : CodedPair j w) (φ : SetTheorySemisentence n)
    {e : Fin n → U} {t : Fin (n+1) → W} (h : Names j w e t) :
    (U ⊧/e φ) ↔ (W ⊧/t (within φ)) :=
  range_iff a.elementary.injective a.elementary.mem_iff a.code φ h

theorem range_sentence [Nonempty U] [Nonempty W] (inj : Function.Injective j)
    (mem : ∀ x y, x ∈ y ↔ j x ∈ j y) (code : ∀ v, v ∈ w ↔ ∃ u, j u = v)
    (σ : SetTheorySentence) : (U↓[ℒₛₑₜ] ⊧ σ) ↔ (W ⊧/![w] (within σ)) :=
  range_iff inj mem code σ (e := ![]) ⟨fun i => Fin.elim0 i,rfl⟩

end Cardinals.Triples.CodedPair
end
