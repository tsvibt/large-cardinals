module
public import ReplaySteel.RankGraphs

@[expose] public section
/-! Use the same translation for set-sized domains and the ambient
structure. Slots below m are reserved for free variables. -/
open FirstOrder FirstOrder.Language SetModel Replay.Refutation.Hilbert
namespace ReplaySteel.Transfer

private theorem slot {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) :
    ∃ i : Fin n, ∀ (V : Type) [L.Structure V] (c : Fin n → V), tv t c = c i := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact ⟨i,fun _ _ _ => rfl⟩
  | func f _ => exact f.elim

theorem translate {n : ℕ} (φ : L.BoundedFormula Empty n) {m : ℕ}
    (v : Fin n → ℕ) (hv : ∀ i, v i < m) :
    ∃ p : Form, ∀ (V : Type) [L.Structure V] (R : V → V → Prop),
      (∀ x y, R x y ↔ x ∈ y) → ∀ (σ : ℕ → V) (c : Fin n → V),
      (∀ i, σ (v i) = c i) → (p.eval R σ ↔ φ.Realize Empty.elim c) := by
  induction φ generalizing m with
  | falsum => exact ⟨.bot,fun _ _ _ _ _ _ _ => Iff.rfl⟩
  | equal s t =>
    obtain ⟨i,hi⟩ := slot s
    obtain ⟨k,hk⟩ := slot t
    refine ⟨.eq (v i) (v k), fun V _ R _ σ c h => ?_⟩
    change σ (v i) = σ (v k) ↔ tv s c = tv t c
    rw [hi,hk,h,h]
  | rel r ts =>
    cases r
    obtain ⟨i,hi⟩ := slot (ts 0)
    obtain ⟨k,hk⟩ := slot (ts 1)
    refine ⟨.mem (v i) (v k), fun V _ R hr σ c h => ?_⟩
    have e : ts = ![ts 0,ts 1] := by funext j; fin_cases j <;> rfl
    rw [Form.eval,hr,h,h,← hi V c,← hk V c]
    exact (realize_memF (ts 0) (ts 1) Empty.elim c).symm.trans
      (by unfold memF Relations.boundedFormula₂; rw [← e]; rfl)
  | imp _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih v hv
    obtain ⟨q,hq⟩ := ik v hv
    exact ⟨.imp p q,fun V _ R hr σ c h => imp_congr (hp V R hr σ c h) (hq V R hr σ c h)⟩
  | @all n _ ih =>
    obtain ⟨p,hp⟩ := ih (m := m+1) (Fin.snoc v m) (by
      refine Fin.lastCases ?_ (fun i => ?_)
      · simp
      simpa using (Nat.lt_succ_of_lt (hv i)))
    refine ⟨.all m p, fun V _ R hr σ c h => ?_⟩
    rw [Form.eval,BoundedFormula.realize_all]
    refine forall_congr' fun x => hp V R hr _ _ ?_
    refine Fin.lastCases ?_ (fun i => ?_)
    · simp [assign]
    simp [assign,Nat.ne_of_lt (hv i),h]

variable {V : Type} [L.Structure V]

theorem indexed {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∃ p : Form, ∀ M : V, ∀ σ : ℕ → W.Points rel M, ∀ c : Fin n → V,
      (∀ i, (σ i.val).val = c i) → (p.eval (W.induced rel M) σ ↔ RIn M φ c) := by
  obtain ⟨p,hp⟩ := translate φ Fin.val (m := n) (fun i => i.isLt)
  refine ⟨p,fun M σ c h => ?_⟩
  let d : Fin n → setSub M := fun i => σ i.val
  rw [← funext h]
  exact (hp (setSub M) (W.induced rel M) (fun _ _ => SetModel.coe_mem_coe) σ d
    (fun _ => rfl)).trans (rIn_iff φ d).symm

end ReplaySteel.Transfer
