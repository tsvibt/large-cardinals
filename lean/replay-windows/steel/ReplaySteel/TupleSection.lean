module
public import ReplaySteel.OmegaBinary

@[expose] public section
/-! Pack the left-nested internal column tuple from the right, accumulating
the numerical suffix. The number of tail columns is an internal ordinal. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V] {m : ℕ} {j d t z : V}

def columnKey (j a : V) := key (succ j) (cut a (succ j))

@[defn] theorem dtColumnKey {j a : (Fin m → V) → V} (hj : DT j) (ha : DT a) :
    DT fun c => columnKey (j c) (a c) := by unfold columnKey; prove_def

theorem column_mem (hj : j ∈ (omega : V)) (a : V) : columnKey j a ∈ (omega : V) :=
  (key_spec (succ_mem_omega hj) (w := cut a (succ j))
    (mem_power.2 fun _ h => by rw [cut,mem_sep] at h; exact h.1)).1

def peel (j _i r : V) : V :=
  opair (pfst (pfst r)) (pair (columnKey j (psnd (pfst r))) (psnd r))

def stack (d j t z : V) := natRec (opair t z) (peel j) d

def pack (d j t z : V) : V :=
  let r := stack d j t z
  pair (columnKey j (pfst (pfst r))) (pair (columnKey j (psnd (pfst r))) (psnd r))

@[defn] theorem dtPack {d j t z : (Fin m → V) → V} (hd : DT d) (hj : DT j)
    (ht : DT t) (hz : DT z) : DT fun c => pack (d c) (j c) (t c) (z c) := by
  unfold pack stack peel pair
  dsimp only
  prove_def

theorem stack_zero (j t z : V) : stack ∅ j t z = opair t z :=
  natRec_empty (H := peel j) (by unfold peel pair; prove_def)

theorem stack_step (hd : d ∈ (omega : V)) (j t z : V) :
    stack (succ d) j t z = peel j d (stack d j t z) :=
  natRec_succ (H := peel j) (by unfold peel pair; prove_def) hd

theorem pack_start (j x y z : V) :
    pack ∅ j (opair x y) z = pair (columnKey j x) (pair (columnKey j y) z) := by
  simp only [pack,stack_zero,pfst_opair,psnd_opair]

theorem stack_push (hd : d ∈ (omega : V)) (j t w z : V) :
    stack (succ d) j (opair t w) z = stack d j t (pair (columnKey j w) z) := by
  refine omega_induction (P := fun i =>
    stack (succ i) j (opair t w) z = stack i j t (pair (columnKey j w) z))
    (by unfold stack peel pair; prove_def) ?_ ?_ hd
  · rw [stack_step empty_mem_omega,stack_zero,stack_zero,peel,pfst_opair,psnd_opair,
      pfst_opair,psnd_opair]
  intro i hi ih
  rw [stack_step (succ_mem_omega hi),ih,stack_step hi]
  rfl

theorem pack_push (hd : d ∈ (omega : V)) (j t w z : V) :
    pack (succ d) j (opair t w) z = pack d j t (pair (columnKey j w) z) := by
  simp only [pack,stack_push hd]

theorem stack_mem {d j z : V} (hd : d ∈ (omega : V)) (hj : j ∈ (omega : V)) (t : V)
    (hz : z ∈ (omega : V)) : psnd (stack d j t z) ∈ (omega : V) := by
  refine omega_induction (P := fun i => psnd (stack i j t z) ∈ (omega : V))
    (by unfold stack peel pair; prove_def) ?_ ?_ hd
  · rwa [stack_zero,psnd_opair]
  intro i hi ih
  rw [stack_step hi,peel,psnd_opair]
  exact pair_mem (column_mem hj _) ih

theorem pack_mem (hd : d ∈ (omega : V)) (hj : j ∈ (omega : V)) (t : V)
    (hz : z ∈ (omega : V)) : pack d j t z ∈ (omega : V) := by
  exact pair_mem (column_mem hj _) (pair_mem (column_mem hj _) (stack_mem hd hj t hz))

def indices (d : V) := bigU omega fun j => repl (states d) fun p => opair j (app p j)

def tuples (d : V) := lam (indices d) fun e => pack d (pfst e) (psnd e) ∅

def entries (d n G : V) := numericBoard (graph V) (tuples d) n G

theorem section_entry (n G u p j d : NatObj V) (hj : j < n) {r : V} (hr : r ∈ states d.val)
    (hs : Relay.sectionCode (binary V) n G u p) :
    opair j.val (app r j.val) ∈ app (board n.val (entries d.val n.val G.val))
      (word n.val u.val) ↔
      Bit p.val (pair j.val (pack d.val j.val (app r j.val) ∅)) := by
  have ix : opair j.val (app r j.val) ∈ indices d.val := by
    rw [indices,mem_bigU]
    exact ⟨_,j.mem,mem_repl_of_mem hr⟩
  have domT : opair j.val (app r j.val) ∈ dom (tuples d.val) := by
    rw [tuples,(isFn_lam _).dom_eq]
    exact ix
  have read : app (tuples d.val) (opair j.val (app r j.val)) =
      pack d.val j.val (app r j.val) ∅ := by
    rw [tuples,app_lam ix,pfst_opair,psnd_opair]
  have hy : app (tuples d.val) (opair j.val (app r j.val)) ∈ (omega : V) := by
    rw [read]
    exact pack_mem d.mem j.mem _ empty_mem_omega
  rw [entries,board_section n.mem hj domT hy ((section_iff _ _ _ _).1 hs),addr_eq j.mem hy,read]

theorem word_zero (n : NatObj V) : word n.val ∅ = ∅ := by
  apply SetModel.ext
  intro i
  rw [word,mem_sep]
  exact iff_of_false (fun h => zero_bit (mem_omega_subset n.mem _ h.1) h.2) (notMem_empty _)

/-- Apply the set-theoretic strategy to each numerical board. The initial
section uses zero. Each subsequent numerical section reads the same entries
as the board at the feedback word, at every legal internal tuple. -/
theorem board_opening (k n G : NatObj V) (h : BoardWin k.val k.val n.val) :
    ∃ (p : NatObj V) (s σ : V), Relay.sectionCode (binary V) n G zero p ∧
      Legal n.val s σ ∧
      ReplaySteel.Internal.Finite.Wins n.val k.val (board n.val (entries k.val n.val G.val))
        (ctx k.val k.val ∅ (put ∅ ∅ (ticket n.val k.val s σ
          (sectionAt (entries k.val n.val G.val) ∅))) ∅ ∅ ∅) ∧
      ∀ (j : NatObj V), j < n → ∀ r, r ∈ states k.val →
        (opair j.val (app r j.val) ∈ sectionAt (entries k.val n.val G.val) ∅ ↔
          Bit p.val (pair j.val (pack k.val j.val (app r j.val) ∅))) := by
  obtain ⟨p,hp⟩ := section_number n G zero
  obtain ⟨s,σ,l,w⟩ := h (entries k.val n.val G.val)
  refine ⟨p,s,σ,hp,l,w,?_⟩
  intro j hj r hr
  have e := section_entry n G zero p j k hj hr hp
  have hw := word_mem n.val (zero (V := V)).val
  rw [board,app_lam hw] at e
  have eq : word n.val (zero (V := V)).val = ∅ := word_zero n
  rw [eq] at e
  exact e

end
end ReplaySteel.Internal.Numerals
