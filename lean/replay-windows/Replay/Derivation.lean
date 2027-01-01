module
public import Replay.Schemata

@[expose] public section

/-! Classical natural deduction for the two-sorted relational language.

The theory consists of axiom instances valid for all values of their free
parameters. Local hypotheses, in contrast, are interpreted in the current
environment. Existential elimination uses a fresh variable at index zero,
shifting the local hypotheses and conclusion past it. The proof rules and
finite support theorem are syntactic and do not mention a cut. -/

set_option autoImplicit false
namespace Replay.Logic.Two
open Replay.Product Replay.Product.Family

def shiftNum (p : Two) := p.rename Nat.succ id
def shiftSet (p : Two) := p.rename id Nat.succ

/-- Instantiate a bound variable at index zero by a free variable.
Higher indices revert to their positions outside the binder. -/
def instantiate (i : ℕ) : ℕ → ℕ
  | 0 => i
  | j + 1 => j

def subNum (p : Two) (i : ℕ) := p.rename (instantiate i) id
def subSet (p : Two) (i : ℕ) := p.rename id (instantiate i)

/-- A derivation from an axiom predicate and a list of local hypotheses. -/
inductive Derives (ax : Two → Prop) : List Two → Two → Prop where
  | axm {Γ p} (ha : ax p) : Derives ax Γ p
  | hyp {Γ p} (hm : p ∈ Γ) : Derives ax Γ p
  | weaken {Γ Δ p} (hs : Γ ⊆ Δ) : Derives ax Γ p → Derives ax Δ p
  | pair {Γ : List Two} {p q : Two} : Derives ax Γ p → Derives ax Γ q → Derives ax Γ (p.conj q)
  | left {Γ : List Two} {p q : Two} : Derives ax Γ (p.conj q) → Derives ax Γ p
  | right {Γ : List Two} {p q : Two} : Derives ax Γ (p.conj q) → Derives ax Γ q
  | negI {Γ : List Two} {p q : Two} : Derives ax (p :: Γ) q → Derives ax (p :: Γ) q.neg → Derives ax Γ p.neg
  | absurd {Γ : List Two} {p q : Two} :
      Derives ax (p.neg :: Γ) q → Derives ax (p.neg :: Γ) q.neg → Derives ax Γ p
  | exNumI {Γ : List Two} {p : Two} {i : ℕ} : Derives ax Γ (p.subNum i) → Derives ax Γ p.exNum
  | exSetI {Γ : List Two} {p : Two} {i : ℕ} : Derives ax Γ (p.subSet i) → Derives ax Γ p.exSet
  | exNumE {Γ : List Two} {p q : Two} : Derives ax Γ p.exNum →
      Derives ax (p :: Γ.map shiftNum) q.shiftNum → Derives ax Γ q
  | exSetE {Γ : List Two} {p q : Two} : Derives ax Γ p.exSet →
      Derives ax (p :: Γ.map shiftSet) q.shiftSet → Derives ax Γ q
  | eqRefl {Γ i} : Derives ax Γ (eq i i)
  | setRefl {Γ i} : Derives ax Γ (setEq i i)
  | eqSubst {Γ : List Two} {p : Two} {i j : ℕ} : Derives ax Γ (eq i j) →
      Derives ax Γ (p.subNum i) → Derives ax Γ (p.subNum j)
  | setSubst {Γ : List Two} {p : Two} {i j : ℕ} : Derives ax Γ (setEq i j) →
      Derives ax Γ (p.subSet i) → Derives ax Γ (p.subSet j)

/-- Theoremhood, with no local hypotheses. -/
def Provable (ax : Two → Prop) (p : Two) : Prop := Derives ax [] p

section Semantics
variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}
variable (p : Two) (h : Arithmetic G) (hc : G.Cut I) (nums : List (Subtype I)) (sets : List (Domain I))

theorem shiftNum_eval (x : Subtype I) :
    p.shiftNum.eval h hc (x :: nums) sets ↔ p.eval h hc nums sets :=
  p.rename_eval _ _ h hc _ _ _ _ (fun _ => rfl) (fun _ => rfl)

theorem shiftSet_eval (X : Domain I) :
    p.shiftSet.eval h hc nums (X :: sets) ↔ p.eval h hc nums sets :=
  p.rename_eval _ _ h hc _ _ _ _ (fun _ => rfl) (fun _ => rfl)

theorem subNum_eval (i : ℕ) :
    (p.subNum i).eval h hc nums sets ↔ p.eval h hc (nums.getD i (beginning hc) :: nums) sets := by
  apply rename_eval
  · intro j
    cases j <;> rfl
  · exact fun _ => rfl

theorem subSet_eval (i : ℕ) :
    (p.subSet i).eval h hc nums sets ↔ p.eval h hc nums (sets.getD i (silent I) :: sets) := by
  apply rename_eval
  · exact fun _ => rfl
  · intro j
    cases j <;> rfl
end Semantics

variable {ax : Two → Prop} {Γ Δ : List Two} {p q r : Two}

section Soundness
variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}

theorem Derives.sound (hp : Derives ax Γ p) (h : Arithmetic G) (hc : G.Cut I)
    (ha : ∀ f, ax f → ∀ nums sets, f.eval h hc nums sets)
    (nums : List (Subtype I)) (sets : List (Domain I))
    (hΓ : ∀ f ∈ Γ, f.eval h hc nums sets) : p.eval h hc nums sets := by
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
    apply (shiftNum_eval _ h hc nums sets t).mp
    apply jh
    simp only [List.forall_mem_cons, List.forall_mem_map, shiftNum_eval]
    exact ⟨ht, hΓ⟩
  | exSetE _ _ ih jh =>
    obtain ⟨w, hw⟩ := ih nums sets hΓ
    apply (shiftSet_eval _ h hc nums sets w).mp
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

theorem Provable.sound (hp : Provable ax p) (h : Arithmetic G) (hc : G.Cut I)
    (ha : ∀ f, ax f → ∀ nums sets, f.eval h hc nums sets)
    (nums : List (Subtype I)) (sets : List (Domain I)) : p.eval h hc nums sets :=
  Derives.sound hp h hc ha nums sets (by simp)
end Soundness

/-! Finite support. Strengthen the induction hypothesis to allow replaying
the derivation over any theory containing the listed axioms. -/
private def Supported (ax : Two → Prop) (Γ : List Two) (p : Two) : Prop :=
  ∃ l : List Two, (∀ f ∈ l, ax f) ∧
    ∀ b : Two → Prop, (∀ f ∈ l, b f) → Derives b Γ p

private theorem closed (rule : ∀ b, Derives b Γ p) : Supported ax Γ p :=
  ⟨[], by simp, fun b _ => rule b⟩

private theorem Supported.one (hp : Supported ax Γ p)
    (rule : ∀ b, Derives b Γ p → Derives b Δ q) : Supported ax Δ q := by
  obtain ⟨l, hl, hl'⟩ := hp
  exact ⟨l, hl, fun b hb => rule b (hl' b hb)⟩

private theorem Supported.two {Θ : List Two} (hp : Supported ax Γ p) (hq : Supported ax Δ q)
    (rule : ∀ b, Derives b Γ p → Derives b Δ q → Derives b Θ r) : Supported ax Θ r := by
  obtain ⟨l, hl, hl'⟩ := hp
  obtain ⟨k, hk, hk'⟩ := hq
  refine ⟨l ++ k, List.forall_mem_append.mpr ⟨hl, hk⟩, fun b hb => ?_⟩
  obtain ⟨bl, bk⟩ := List.forall_mem_append.mp hb
  exact rule b (hl' b bl) (hk' b bk)

private theorem Derives.supported (hp : Derives ax Γ p) : Supported ax Γ p := by
  induction hp with
  | @axm _ f hf => exact ⟨[f], by simpa, fun _ hb => .axm (hb f (by simp))⟩
  | hyp hm => exact closed fun _ => .hyp hm
  | weaken hs _ ih => exact ih.one fun _ => .weaken hs
  | pair _ _ ih jh => exact ih.two jh fun _ => .pair
  | left _ ih => exact ih.one fun _ => .left
  | right _ ih => exact ih.one fun _ => .right
  | negI _ _ ih jh => exact ih.two jh fun _ => .negI
  | absurd _ _ ih jh => exact ih.two jh fun _ => .absurd
  | exNumI _ ih => exact ih.one fun _ => .exNumI
  | exSetI _ ih => exact ih.one fun _ => .exSetI
  | exNumE _ _ ih jh => exact ih.two jh fun _ => .exNumE
  | exSetE _ _ ih jh => exact ih.two jh fun _ => .exSetE
  | eqRefl => exact closed fun _ => .eqRefl
  | setRefl => exact closed fun _ => .setRefl
  | eqSubst _ _ ih jh => exact ih.two jh fun _ => .eqSubst
  | setSubst _ _ ih jh => exact ih.two jh fun _ => .setSubst

theorem Derives.mono {b : Two → Prop} (hp : Derives ax Γ p)
    (ha : ∀ f, ax f → b f) : Derives b Γ p := by
  obtain ⟨_, hl, hd⟩ := hp.supported
  exact hd b fun f hm => ha f (hl f hm)

theorem Derives.finite (hp : Derives ax Γ p) :
    ∃ l : List Two, (∀ f ∈ l, ax f) ∧ Derives (fun f => f ∈ l) Γ p := by
  obtain ⟨l, hl, hd⟩ := hp.supported
  exact ⟨l, hl, hd _ (fun _ hm => hm)⟩

theorem Provable.mono {b : Two → Prop} (hp : Provable ax p)
    (ha : ∀ f, ax f → b f) : Provable b p := Derives.mono hp ha

theorem Provable.finite (hp : Provable ax p) :
    ∃ l : List Two, (∀ f ∈ l, ax f) ∧ Provable (fun f => f ∈ l) p :=
  Derives.finite hp

/-- No formula and its negation are both theorems. -/
def Consistent (ax : Two → Prop) : Prop :=
  ∀ p, Provable ax p → Provable ax p.neg → False

/-- A different arithmetic cut may be used for each finite list of axioms. -/
theorem consistent_of_finite_cuts
    (models : ∀ l : List Two, (∀ f ∈ l, ax f) →
      ∃ (d : ℕ) (G : Family d) (I : G.Tick → Prop) (h : Arithmetic G) (hc : G.Cut I),
        ∀ f ∈ l, ∀ nums sets, f.eval h hc nums sets) : Consistent ax := by
  intro p hp hn
  have bad : Provable ax (p.conj p.neg) := Derives.pair hp hn
  obtain ⟨l, hl, hd⟩ := bad.finite
  obtain ⟨_, _, _, h, hc, ha⟩ := models l hl
  have hh := hd.sound h hc ha [] []
  exact hh.2 hh.1

/-! Derived introduction and elimination rules. -/
namespace Derives

theorem cut (hp : Derives ax Γ p) (hq : Derives ax (p :: Γ) q) : Derives ax Γ q := by
  apply absurd (q := p)
  · exact hp.weaken (List.subset_cons_self ..)
  · apply negI (q := q)
    · exact hq.weaken (List.cons_subset_cons _ (List.subset_cons_self ..))
    · exact .hyp (by simp)

theorem impI (h : Derives ax (p :: Γ) q) : Derives ax Γ (p.imp q) := by
  have hc : Derives ax (p.conj q.neg :: Γ) (p.conj q.neg) := .hyp (by simp)
  have hq := h.weaken (List.cons_subset_cons p (List.subset_cons_self (p.conj q.neg) Γ))
  exact .negI (hc.left.cut hq) hc.right

theorem impE (h : Derives ax Γ (p.imp q)) (hp : Derives ax Γ p) : Derives ax Γ q := by
  apply absurd (q := p.conj q.neg)
  · exact .pair (hp.weaken (List.subset_cons_self ..)) (.hyp (by simp))
  · exact h.weaken (List.subset_cons_self ..)

theorem allNumI (h : Derives ax (Γ.map shiftNum) p) : Derives ax Γ p.allNum := by
  let b := p.neg.exNum
  have hb : Derives ax (b :: Γ) b := .hyp (by simp)
  apply negI (q := b)
  · exact hb
  · apply exNumE hb
    apply negI (q := p)
    · apply h.weaken
      exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _
        (List.subset_cons_self ..))
    · exact .hyp (by simp)

theorem allSetI (h : Derives ax (Γ.map shiftSet) p) : Derives ax Γ p.allSet := by
  let b := p.neg.exSet
  have hb : Derives ax (b :: Γ) b := .hyp (by simp)
  apply negI (q := b)
  · exact hb
  · apply exSetE hb
    apply negI (q := p)
    · apply h.weaken
      exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _
        (List.subset_cons_self ..))
    · exact .hyp (by simp)

theorem allNumE (i : ℕ) (h : Derives ax Γ p.allNum) : Derives ax Γ (p.subNum i) := by
  apply absurd (q := p.neg.exNum)
  · exact exNumI (i := i) (.hyp (List.mem_cons_self ..))
  · exact h.weaken (List.subset_cons_self ..)

theorem allSetE (i : ℕ) (h : Derives ax Γ p.allSet) : Derives ax Γ (p.subSet i) := by
  apply absurd (q := p.neg.exSet)
  · exact exSetI (i := i) (.hyp (List.mem_cons_self ..))
  · exact h.weaken (List.subset_cons_self ..)

end Derives
end Replay.Logic.Two
