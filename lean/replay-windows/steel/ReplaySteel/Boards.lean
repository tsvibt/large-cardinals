module
public import ReplaySteel.Minimax

@[expose] public section

/-! Specialize arbitrary designations to the original causal boards.
The positive entries of A have shape ((j, tuple), start-prefix). -/

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal.Finite
noncomputable section
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {M : ℕ}

def sectionAt (A w : V) : V :=
  sep (dom A) fun e => opair e (cut w (succ (pfst e))) ∈ A

@[defn] theorem dSectionAt {A w : (Fin M → V) → V} (hA : DT A) (hw : DT w) :
    DT fun c => sectionAt (A c) (w c) := by unfold sectionAt; prove_def

def board (n A : V) : V := lam (power n) (sectionAt A)

theorem board_entry {n w : V} (hw : w ∈ power n) (A j p : V) :
    opair j p ∈ app (board n A) w ↔ opair (opair j p) (cut w (succ j)) ∈ A := by
  rw [board,app_lam hw,sectionAt,mem_sep,pfst_opair]
  exact ⟨And.right,fun h => ⟨mem_dom.2 ⟨_,h⟩,h⟩⟩

theorem board_output {n w : V} (hn : n ∈ (omega : V)) (hw : w ∈ power n) (A p j : V) :
    j ∈ cut (output (app (board n A) w) p) n ↔
    j ∈ n ∧ opair (opair j (app p j)) (cut w (succ j)) ∈ A := by
  rw [cut,mem_sep,output,mem_sep,board_entry hw]
  exact and_congr_right fun hj => and_iff_right (mem_omega_subset hn j hj)

theorem ticket_play {w n : V} (hw : w ∈ power n) (d s σ P : V) :
    app (ticket n d s σ P) w = job s P ∅ d (publicPair s (reply s σ n w) w) := by
  rw [ticket,app_lam hw]

/-- The model’s feedback game, using binary words as
subsets of the horizon and zero-based indices. -/
def BoardWin (d k n : V) : Prop :=
  ∀ A, ∃ s σ, Legal n s σ ∧ Wins n d (board n A)
    (ctx k k ∅ (put ∅ ∅ (ticket n d s σ (sectionAt A ∅))) ∅ ∅ ∅)

@[defn] theorem dBoardWin {d k n : (Fin M → V) → V} (hd : DT d) (hk : DT k) (hn : DT n) :
    DP fun c => BoardWin (d c) (k c) (n c) := by unfold BoardWin Wins board; prove_def

theorem board_horizons {f : V} (hf : WoodinSequence f) {d k : V}
    (hd : d ∈ (omega : V)) (hk : k ∈ (omega : V)) :
    ∃ n, n ∈ (omega : V) ∧ k ∈ n ∧ BoardWin d k n := by
  obtain ⟨n,hn,lt,h⟩ := internal_RW hf hd hk
  refine ⟨n,hn,lt,fun A => ?_⟩
  have init : app (board n A) ∅ = sectionAt A ∅ := by
    rw [board,app_lam (mem_power.2 (show (∅ : V) ⊆ n from fun _ t => (notMem_empty _ t).elim))]
  have r := h (board n A)
  rwa [init] at r

def RW (V : Type u) [L.Structure V] [IsZFC V] : Prop :=
  ∀ k, k ∈ (omega : V) → k ≠ ∅ → ∃ n, n ∈ (omega : V) ∧ k ∈ n ∧ BoardWin k k n

theorem diagonal {f : V} (hf : WoodinSequence f) : RW V :=
  fun _ hk _ => board_horizons hf hk hk

end
end ReplaySteel.Internal.Finite
