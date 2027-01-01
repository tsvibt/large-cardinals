module
public import Replay.RelayProgram
public import Replay.RelayMachine

@[expose] public section

/-! An encoded row is recurrent on the cut precisely when the
original row is recurrent. This uses closure of the cut and avoids
any synchronization assumption between adjacent physical windows. -/
set_option autoImplicit false
namespace Replay.Host.Relay
open Lower Binary
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}
  {I : X → Prop} (C : R.Cut I)

include C
private theorem next_mem {x} (hx : I x) : I (R.ops.next x) := C.next_mem ⟨x,hx⟩

private theorem pair_mem {x y} (hx : I x) (hy : I y) : I (R.pair x y) := by
  have hs := C.plus_mem ⟨x,hx⟩ ⟨y,hy⟩
  have hm := C.times_mem ⟨_,hs⟩ ⟨_,hs⟩
  exact C.plus_mem ⟨_,hm⟩ ⟨x,hx⟩

private theorem ceiling_mem {b} (hb : I b) (l : ℕ) : I (ceiling R b l) := by
  apply next_mem C
  apply pair_mem C hb
  induction l with
  | zero => exact C.zero
  | succ l ih =>
    rw [List.replicate_succ]
    exact pair_mem C (C.exp _ (next_mem C hb)) ih

private theorem slot_mem {x} (hx : I x) : I (slot R x) :=
  C.plus_mem ⟨_,next_mem C hx⟩ ⟨_,next_mem C hx⟩

variable [Countable X] (h : R.Laws) (ind : Arith.Scheme B)
  {N : X} (below : ∀ j, I j → j < N)
include h ind below

/-- For each input tuple, all occupied slots coming from times below
a given cut element have a common bound in the cut. -/
theorem recurrent {u p v : X} {xs : List X}
    (written : ∀ a, slot R a < N → (R.digit u (slot R a) = true ↔ R.digit p a = true))
    (encoded : ∀ j, R.ops.next R.ops.base ≤ j → j < N →
      (R.digit v j = true ↔ payload B j (u :: xs))) :
    Recurrent I R.digit v ↔
      ∀ x, I x → ∃ i, I i ∧ x ≤ i ∧ R.digit p (B.index i xs) = true := by
  have pair := B.pairing ind.induction h
  constructor
  · intro rec x hx
    let m := ceiling R x xs.length
    obtain ⟨j,hj,le,bit⟩ := rec _ (slot_mem C (ceiling_mem C hx xs.length))
    have pos := (h.basic.least m).trans_lt ((slot_late h ind m).trans_le le)
    obtain ⟨hit,i,hi,eq⟩ := (encoded j ((h.basic.next_le _ _).mpr pos) (below j hj)).mp bit
    change slot R (B.index i xs) = j at eq
    subst j
    refine ⟨i,C.down _ _ hj hi,?_,(written _ (below _ hj)).mp hit⟩
    exact le_of_not_gt fun lt => not_lt_of_ge le (slot_strict h ind (B.index_lt h pair lt xs))
  · intro raw x hx
    obtain ⟨i,hi,hx',bit⟩ := raw x hx
    have idx : I (B.index i xs) := C.down _ _ (ceiling_mem C (next_mem C hi) xs.length)
      (B.index_lt h pair (current h i) xs).le
    have hj := slot_mem C idx
    have lt : i < slot R (B.index i xs) :=
      (Diagonal.left_le h ind i _).trans_lt (slot_late h ind _)
    have pos := (h.basic.least i).trans_lt lt
    exact ⟨_,hj,hx'.trans lt.le,(encoded _ ((h.basic.next_le _ _).mpr pos) (below _ hj)).mpr
      ⟨(written _ (below _ hj)).mpr bit,i,lt.le,rfl⟩⟩

variable {d : ℕ} {L : Launch X X X} (hn : R.ops.next R.ops.base < N)
  (real : Realizes (machine h (programLabel B h d)) N L)
include hn real

theorem copy_row {u p : X} (issue : Issue R N u) (tag : R.digit u R.ops.base = true)
    (written : ∀ i, slot R i < N → (R.digit u (slot R i) = true ↔ R.digit p i = true))
    (a w : X) (zs : List X) :
    Recurrent I R.digit ((L u a w).out zs) ↔
    Recurrent I R.digit ((B.launch ind.induction h N d p a w).out zs) := by
  obtain ⟨_,_,_,v,hv,out⟩ := real u a w
  obtain ⟨_,_,_,v',hv',out'⟩ := B.launch_spec ind.induction h N d p a w
  let b := R.digit a R.ops.base
  let tracks := fun r => ((if b then r else w) :: (if b then w else r) ::
    normalize R d zs)
  have idx (i : X) (hi : i < N) : B.index i (tracks v) = B.index i (tracks v') := by
    have key : B.key v (R.ops.next i) = B.key v' (R.ops.next i) :=
      B.key_eq _ _ _ (fun j hj =>
        (hv j (hj.trans_le ((h.basic.next_le _ _).mpr hi))).trans
          (hv' j (hj.trans_le ((h.basic.next_le _ _).mpr hi))).symm)
    cases eq : b <;> simp only [tracks,eq,Bool.false_eq_true,↓reduceIte,index,List.map_cons,key]
  have enc (j) (hj : R.ops.next R.ops.base ≤ j) (lt : j < N) :
      R.digit ((L u a w).out zs) j = true ↔ payload B j (u :: tracks v) :=
    (out zs j lt).trans (machine_payload h _ _ _ _ hj (issue.one h hn) tag)
  rw [recurrent C h ind below written enc]
  unfold Recurrent
  exact forall_congr' fun _ => forall_congr' fun _ => exists_congr fun i =>
    and_congr_right fun hi => and_congr_right fun _ => by
      rw [out' zs i (below i hi),idx i (below i hi)]

/-- Each virtual table p has an issuable word, fixed before the
policy and its opponent are chosen. -/
theorem determined (det : DeterminedOn (issued L R N) R.digit I) :
    DeterminedOn (B.launch ind.induction h N d) R.digit I := by
  intro p
  obtain ⟨u,hu,tag,decode⟩ := program h ind ((current h _).trans hn) p
  obtain ⟨a,ha⟩ := det ⟨u,hu⟩
  refine ⟨a,fun w => ?_⟩
  have holds := ha w
  change Holds (L u a w).left (L u a w).turn (L u a w).side
    (fun zs => Recurrent I R.digit ((L u a w).out zs)) at holds
  have eq := funext fun zs => propext (copy_row C h ind below hn real hu tag decode a w zs)
  obtain ⟨hl,ht,hs,_⟩ := real u a w
  rw [hl,ht,hs,eq] at holds
  exact holds

end Replay.Host.Relay
