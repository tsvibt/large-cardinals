module
public import Replay.RelayInterface
public import Replay.CertificateAtoms

@[expose] public section

/-! Tabulate a visible causal board in the host and ignore the hidden
suffix. The suffix bound only concerns the addresses of views. -/
set_option autoImplicit false
namespace Replay.Host.Relay
open Lower Binary
variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}
  {d : ℕ} (h : R.Laws) (ind : B.Induction)
include h ind

theorem sections (D : Label B d) (N : X) :
    ∃ f : X → X, (∀ u v, (∀ j, j < N → R.digit u j = R.digit v j) → f u = f v) ∧
      ∀ u j, j < N → ∀ xs : List X, xs.length = d+2 →
        (R.digit (f u) (B.index j xs) = true ↔ D.read j (u :: xs)) := by
  have exists_table (u : X) := B.tabulate ind h (B.pairing ind h) N (d+2)
    (fun j xs => D.read j (u :: xs))
    (by
      intro t xs ys hx hy agree
      apply D.causal t (u :: xs) (u :: ys) (congrArg Nat.succ hx) (congrArg Nat.succ hy)
      rintro (_|i) j hj
      · rfl
      exact agree i j hj)
    (by
      intro V _ t xs ht hx
      exact D.form t ((fun _ => u) :: xs) ht (List.forall_mem_cons.mpr ⟨.const _,hx⟩))
  choose g hg using exists_table
  refine ⟨fun u => g (B.key u N),fun u v e => congrArg g (B.key_eq u v N e),?_⟩
  intro u j hj xs hx
  apply (hg _ _ hj _ hx).trans
  apply D.causal j (B.key u N :: xs) (u :: xs) (congrArg Nat.succ hx) (congrArg Nat.succ hx)
  rintro (_|i) k hk
  · exact B.low u N k (hk.trans_lt hj)
  rfl

private theorem swap (p T : X) :
    ∃ G, ∀ a b c, R.pair a (R.pair b c) < T →
      R.digit G (R.pair a (R.pair b c)) = R.digit p (R.pair b (R.pair a c)) := by
  let cell := fun i => ∃ a b c, R.pair a (R.pair b c) = i ∧
    R.digit p (R.pair b (R.pair a c)) = true
  have form : ∀ {V : Type} [Frame X V] {i : V → X}, B.Term i → B.Form (fun v => cell (i v)) := by
    intro V _ i hi
    unfold cell
    apply Form.ex
    apply Form.ex
    apply Form.ex
    have a : B.Term (fun v : X × X × X × V => v.2.2.1) := .lift (.lift .top)
    have b : B.Term (fun v : X × X × X × V => v.2.1) := .lift .top
    exact .conj (.eq (a.pair (b.pair .top)) hi.lift.lift.lift)
      (.bit true (.const p) (b.pair (a.pair .top)))
  obtain ⟨G,hg⟩ := B.word_of_form ind h cell form T
  have pair := B.pairing ind h
  refine ⟨G,fun a b c ht => Bool.eq_iff_iff.mpr ((hg _ ht).trans ⟨?_,fun e => ⟨a,b,c,rfl,e⟩⟩)⟩
  rintro ⟨x,y,z,he,hy⟩
  obtain ⟨rfl,e⟩ := pair.inj he
  obtain ⟨rfl,rfl⟩ := pair.inj e
  exact hy

theorem tabulate (D : Label B d) (N H : X) :
    ∃ G f, Padded B N H d G f ∧
      Realizes D N (fun u => B.launch ind h N d (f u)) ∧
      ∀ u v, (∀ j, j < N → R.digit u j = R.digit v j) → f u = f v := by
  have pair := B.pairing ind h
  obtain ⟨q,hq⟩ := B.tabulate ind h pair N (d+3) D.read D.causal D.form
  obtain ⟨f,agree,hf⟩ := sections h ind D N
  obtain ⟨g,hg⟩ := Diagonal.pad h ind N H (d+3)
  let k := max N (R.exp (R.ops.next N))
  let bound := R.ops.next (Diagonal.glue R (List.replicate (d+4) k) H)
  obtain ⟨G,hs⟩ := swap h ind (g q) bound
  refine ⟨G,f,?_,?_,agree⟩
  · intro u p sec j hj xs hl Y hy
    let ks := fun w => B.key w (R.ops.next j)
    have hk (w) : ks w ≤ k := by
      have le : R.ops.next j ≤ N := (h.basic.next_le _ _).mpr hj
      have le' : R.ops.next (R.ops.next j) ≤ R.ops.next N :=
        (h.basic.next_le _ _).mpr (le.trans_lt (current h N))
      exact (B.range _ _).2.le.trans ((h.mono le').trans (le_max_right _ _))
    let fields := ks u :: j :: xs.map ks
    have len : fields.length = d+4 := by simp [fields,hl]
    have small : ∀ i ∈ fields, i ≤ k := by
      simp only [fields,List.forall_mem_cons,List.forall_mem_map]
      exact ⟨hk u,hj.le.trans (le_max_left _ _),fun w _ => hk w⟩
    have ht : Diagonal.glue R fields Y < bound := by
      apply (below_next h).mpr
      simpa only [len] using Diagonal.glue_le pair small hy
    have hx : (u :: xs).length = d+3 := congrArg Nat.succ hl
    exact (sec j hj (Diagonal.glue R (xs.map ks) Y)).trans
      ((hs (ks u) j _ ht).trans ((hg q j hj _ hx Y hy).trans
        (Bool.eq_iff_iff.mpr ((hq j hj _ hx).trans (hf u j hj xs hl).symm))))
  · intro u a w
    obtain ⟨hl,ht,hb,v,hv,ho⟩ := B.launch_spec ind h N d (f u) a w
    refine ⟨hl,ht,hb,v,hv,fun zs j hj => ?_⟩
    rw [ho zs j hj]
    exact hf _ _ hj _ (by simp)

end Replay.Host.Relay
