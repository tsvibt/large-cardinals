module
public import Replay.HostAxioms

@[expose] public section

/-! Soundness for arbitrary interpretations of the two-sorted language
and preservation of bounded arithmetic along initial embeddings. -/
set_option autoImplicit false
namespace Replay.Host.Model
open Logic Product.Family
open Logic.Two (Derives Provable)
variable {X S : Type} [LinearOrder X] (M : Model X S)
variable (p : Two) (nums : List X) (sets : List S)

theorem setEq_eval (i j : ℕ) :
    M.eval (Two.setEq i j) nums sets ↔ sets.getD i M.empty = sets.getD j M.empty := by
  simp only [Two.setEq, allNum_eval, both_eval, eval, List.getD_cons_zero]
  constructor
  · intro he
    apply M.ext
    funext n
    exact Bool.eq_iff_iff.mpr (he n)
  · intro he
    simp only [he, iff_self, implies_true]

theorem shiftNum_eval (x : X) :
    M.eval p.shiftNum (x :: nums) sets ↔ M.eval p nums sets :=
  M.rename_eval p _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)

theorem shiftSet_eval (W : S) :
    M.eval p.shiftSet nums (W :: sets) ↔ M.eval p nums sets :=
  M.rename_eval p _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)

theorem subNum_eval (i : ℕ) :
    M.eval (p.subNum i) nums sets ↔ M.eval p (nums.getD i (M.ops.base) :: nums) sets := by
  apply rename_eval
  · intro j
    cases j <;> rfl
  · exact fun _ => rfl

theorem subSet_eval (i : ℕ) :
    M.eval (p.subSet i) nums sets ↔ M.eval p nums (sets.getD i (M.empty) :: sets) := by
  apply rename_eval
  · exact fun _ => rfl
  · intro j
    cases j <;> rfl

variable {ax : Two → Prop} {Γ : List Two}

theorem derivation_sound {p : Two} (hp : Derives ax Γ p)
    (ha : ∀ f, ax f → ∀ nums sets, M.eval f nums sets)
    (nums : List X) (sets : List S)
    (hΓ : ∀ f ∈ Γ, M.eval f nums sets) : M.eval p nums sets := by
  induction hp generalizing nums sets with
  | axm hf => exact ha _ hf _ _
  | hyp hf => exact hΓ _ hf
  | weaken hs _ ih => exact ih nums sets (fun f hf => hΓ f (hs hf))
  | pair _ _ ih jh => exact ⟨ih _ _ hΓ, jh _ _ hΓ⟩
  | left _ ih => exact (ih _ _ hΓ).1
  | right _ ih => exact (ih _ _ hΓ).2
  | negI _ _ ih jh =>
    intro hf
    exact jh _ _ (List.forall_mem_cons.mpr ⟨hf, hΓ⟩) (ih _ _ (List.forall_mem_cons.mpr ⟨hf, hΓ⟩))
  | absurd _ _ ih jh =>
    by_contra hf
    exact jh _ _ (List.forall_mem_cons.mpr ⟨hf, hΓ⟩) (ih _ _ (List.forall_mem_cons.mpr ⟨hf, hΓ⟩))
  | exNumI _ ih => exact ⟨_, (subNum_eval ..).mp (ih _ _ hΓ)⟩
  | exSetI _ ih => exact ⟨_, (subSet_eval ..).mp (ih _ _ hΓ)⟩
  | exNumE _ _ ih jh =>
    obtain ⟨t, ht⟩ := ih nums sets hΓ
    apply (M.shiftNum_eval _ nums sets t).mp
    apply jh
    simp only [List.forall_mem_cons, List.forall_mem_map, shiftNum_eval]
    exact ⟨ht, hΓ⟩
  | exSetE _ _ ih jh =>
    obtain ⟨w, hw⟩ := ih nums sets hΓ
    apply (M.shiftSet_eval _ nums sets w).mp
    apply jh
    simp only [List.forall_mem_cons, List.forall_mem_map, shiftSet_eval]
    exact ⟨hw, hΓ⟩
  | eqRefl => exact rfl
  | setRefl => exact (setEq_eval ..).mpr rfl
  | eqSubst _ _ ih jh =>
    have he := ih nums sets hΓ
    simp only [eval] at he
    rw [subNum_eval, ← he]
    exact (subNum_eval ..).mp (jh _ _ hΓ)
  | setSubst _ _ ih jh =>
    have he := (setEq_eval ..).mp (ih nums sets hΓ)
    rw [subSet_eval, ← he]
    exact (subSet_eval ..).mp (jh _ _ hΓ)

theorem sound {p : Two} (hp : Provable ax p)
    (ha : ∀ f, ax f → ∀ nums sets, M.eval f nums sets)
    (nums : List X) (sets : List S) : M.eval p nums sets :=
  M.derivation_sound hp ha nums sets (by simp)

open ArTerm (skip bounds)
open ArForm (toTwo sat piTwo)

theorem skip_eval (p : Two)
    (x y : X) (xs : List X) (sets : List S) :
    M.eval (skip p) (x :: y :: xs) sets ↔ M.eval p (x :: xs) sets := by
  apply rename_eval
  · intro i
    cases i <;> rfl
  · exact fun _ => rfl

theorem graph_eval (t : ArTerm)
    (x : X) (xs : List X) (sets : List S) :
    M.eval t.graph (x :: xs) sets ↔ x = t.eval M.ops xs := by
  induction t generalizing x with
  | var | zero => rfl
  | succ t ih =>
    simp only [ArTerm.graph, eval, skip_eval, ih, List.getD_cons_zero, List.getD_cons_succ,
      exists_eq_left, ArTerm.eval]
    exact eq_comm
  | add s t ih jh | mul s t ih jh =>
    simp only [ArTerm.graph, eval, skip_eval, ih, jh, List.getD_cons_zero, List.getD_cons_succ,
      exists_eq_left, ArTerm.eval]
    exact eq_comm

theorem bounds_eval (t : ArTerm)
    (x : X) (xs : List X) (sets : List S) :
    M.eval t.bounds (x :: xs) sets ↔ x ≤ t.eval M.ops xs := by
  simp only [bounds, eval, skip_eval, graph_eval, List.getD_cons_zero,
    List.getD_cons_succ, exists_eq_left, not_lt]

theorem toTwo_eval (φ : ArForm)
    (xs : List X) (sets : List S) :
    M.eval φ.toTwo xs sets ↔ φ.sat M.ops xs := by
  induction φ generalizing xs with
  | eq | le =>
    simp only [toTwo, eval, graph_eval, bounds_eval, exists_eq_left, sat]
  | neg φ ih => exact not_congr (ih _)
  | conj φ ψ ih jh => exact and_congr (ih _) (jh _)
  | bex t φ ih => simp only [toTwo, eval, bounds_eval, ih, sat]

theorem piTwo_eval_all (φ : ArForm)
    (xs : List X) (sets : List S) :
    M.eval φ.piTwo xs sets ↔ ∀ a : X, ∃ b : X, φ.sat M.ops [b,a] := by
  simp only [piTwo, allNum_eval, eval, List.getD_cons_zero, exists_eq_left]
  refine forall_congr' fun a => exists_congr fun b => ?_
  rw [← M.toTwo_eval φ [b,a] sets]
  apply rename_eval
  · intro i
    match i with
    | 0 | 1 | _ + 2 => rfl
  · exact fun _ => rfl

theorem piTwo_eval (φ : ArForm) :
    M.eval φ.piTwo [] [] ↔ ∀ a : X, ∃ b : X, φ.sat M.ops [b,a] :=
  M.piTwo_eval_all φ [] []

/-- Any input reached by the initial segment has a witness in the larger
arithmetic, and this witness belongs to the image. -/
theorem transfer {Y : Type} [LE Y] {B : Operations Y}
    (e : InitialMap M.ops B) (φ : ArForm) (hp : Provable ax φ.piTwo)
    (ha : ∀ f, ax f → ∀ ns ss, M.eval f ns ss) (a : Y) (k : X) (hk : a ≤ e.embed k) :
    ∃ b : X, φ.sat B [e.embed b,a] := by
  obtain ⟨x,rfl⟩ := e.down a k hk
  obtain ⟨b,hb⟩ := (M.piTwo_eval φ).mp (M.sound hp ha [] []) x
  exact ⟨b,(e.absolute φ [b,x]).mp hb⟩

end Replay.Host.Model
