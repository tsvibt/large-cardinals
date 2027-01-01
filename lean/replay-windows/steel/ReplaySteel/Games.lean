module
public import ReplaySteel.Projective
public import SetModel.Determinacy.Lipschitz

@[expose] public section

/-! Turn the model's contracting and nonexpansive responses into bit policies. -/

open FirstOrder FirstOrder.Language SetModel
open Replay.Hom.Code
namespace ReplaySteel
noncomputable section

universe u
variable {V : Type u} [L.Structure V] [IsZFC V]

def pad {n : ℕ} (a : Replay.Word n) : Replay.Stream :=
  fun i => if h : i < n then a ⟨i,h⟩ else false

/-- A's output at j can use exactly j opponent digits. B can use j+1. -/
theorem response {A : V} (hd : IsDet omega evs A) :
    ∃ (b : Bool) (f : V), IsFunc f (Rl V) (Rl V) ∧
      (∀ x y, x ∈ Rl V → y ∈ Rl V → ∀ j : ℕ,
        rst x (num (Replay.obs b j)) = rst y (num (Replay.obs b j)) →
        app (app f x) (num j) = app (app f y) (num j)) ∧
      ∀ x, x ∈ Rl V →
        ((if b then jn (app f x) x else jn x (app f x)) ∈ A ↔ b = true) := by
  rcases hd.lip with ⟨f,hf,hw⟩ | ⟨f,hf,hw⟩
  · refine ⟨true,f,hf.1,?_,fun x hx => iff_of_true (hw x hx) rfl⟩
    intro x y hx hy j e
    exact app_eq_of_rst (hf.1.app_mem hy) (hf.1.app_mem hx) (num_mem_omega j)
      (hf.2 x y _ hx hy (num_mem_omega j) e)
  · refine ⟨false,f,hf.1,?_,fun x hx => iff_of_false (hw x hx) (by decide)⟩
    intro x y hx hy j e
    exact app_eq_of_rst (hf.1.app_mem hy) (hf.1.app_mem hx) (num_mem_omega j)
      (hf.2 x y _ hx hy (num_mem_omega (j+1)) e)

theorem determines (H : FullOmega V) {A : V} {D : Replay.Stream → Replay.Stream → Prop}
    (e : ∀ r : V, r ∈ Rl V → (r ∈ A ↔ D (bits (evn r)) (bits (odd r))))
    (hd : IsDet omega evs A) : Replay.Determines D := by
  obtain ⟨a,f,hf,causal,win⟩ := response hd
  obtain ⟨enc,he⟩ := Classical.skolem.mp (fun w : Replay.Stream => H.realize (write w))
  have same (u w : Replay.Stream) (k : ℕ) (h : ∀ i, i < k → u i = w i) :
      rst (enc u) (num k) = rst (enc w) (num k) := by
    induction k with
    | zero => rw [num,rst_empty,rst_empty]
    | succ k ih =>
      have hk := num_mem_omega (V := V) k
      rw [num,← (mem_Rl.1 (he u).1).snoc_rst hk,← (mem_Rl.1 (he w).1).snoc_rst hk,
        ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),(he u).2,(he w).2]
      simp only [write,h k (Nat.lt_succ_self k)]
  let reply := fun w => bits (app f (enc w))
  let policy : Replay.Strategy := ⟨a,fun j u => reply (pad u) j⟩
  refine ⟨policy,fun w => ?_⟩
  have hw := (he w).1
  have act : policy.reply w = reply w := by
    funext j
    let u := pad (Replay.initial w (Replay.obs a j))
    have agree : ∀ i, i < Replay.obs a j → u i = w i :=
      fun i hi => by simp only [u,pad,dite_eq_left hi,Replay.initial]
    have eq := causal (enc u) (enc w) (he u).1 hw j (same u w _ agree)
    change reply u j = reply w j
    exact congrArg (fun z : V => decide (Function.invFun (num : ℕ → V) z = 1)) eq
  have decode : bits (enc w) = w := by rw [bits,tape_eq (he w).2,read_write]
  have play (x y : V) (hx : x ∈ Rl V) (hy : y ∈ Rl V) :
      jn x y ∈ A ↔ D (bits x) (bits y) := by
    rw [e _ (jn_mem hx hy),evn_jn hx hy,odd_jn hx hy]
  have result := win (enc w) hw
  rw [act]
  change (if a then D (reply w) w else D w (reply w)) ↔ a = true
  cases a
  · change jn (enc w) (app f (enc w)) ∈ A ↔ false = true at result
    rw [play _ _ hw (hf.app_mem hw),decode] at result
    exact result
  · change jn (app f (enc w)) (enc w) ∈ A ↔ true = true at result
    rw [play _ _ (hf.app_mem hw) hw,decode] at result
    exact result

theorem pd (H : FullOmega V) (h : DerivedModel.PD V) : Replay.PD := by
  intro P hp
  obtain ⟨A,hA,e⟩ := rep_projective H hp View.start
  exact determines H (A := A) (D := fun x y => P x y []) e (h A hA)

end
end ReplaySteel
