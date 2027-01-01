module
public import ReplaySteel.Bounds

@[expose] public section
/-! A single numerical view table works for all internal tuples up to
the specified depth, including all representatives of the public pair. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V] {h d i j : V}

def ViewAt (h d t : V) : Prop :=
  ∃ i, i ∈ succ d ∧ ∃ r, r ∈ states i ∧ ∃ j, j ∈ succ h ∧
    t = four i (suffix i h r ∅) j (suffix i j r ∅)

theorem view_table (hh : h ∈ (omega : V)) (hd : d ∈ (omega : V)) :
    ∃ H, H ∈ (omega : V) ∧ ∀ t, t ∈ (omega : V) → (Bit H t ↔ ViewAt h d t) := by
  have hn := succ_mem_omega hh
  let M := limit (succ h) d
  have hm := limit_mem hn hd
  let B := four d M h M
  have hb : B ∈ (omega : V) := four_mem hd hm hh hm
  obtain ⟨H,oh,read⟩ := encode (succ_mem_omega hb) (sep (succ B) (ViewAt h d))
    (mem_power.2 fun _ t => by rw [mem_sep (by unfold ViewAt; prove_def)] at t; exact t.1)
  refine ⟨H,oh,fun t ht => ?_⟩
  rw [read t ht,mem_sep (by unfold ViewAt; prove_def)]
  apply and_iff_right_of_imp
  rintro ⟨i,hi,r,_,j,hj,rfl⟩
  have oi := mem_omega_subset (succ_mem_omega hd) _ hi
  have oj := mem_omega_subset hn _ hj
  have bound (k : V) (hk : k ∈ succ h) : suffix i k r ∅ ⊆ M := fun _ x =>
    limit_mono hn hd _ hi _ (suffix_bound hn hk oi (app r k) _ x)
  exact ((isOrd_of_mem_omega ht).mem_succ_iff (isOrd_of_mem_omega hb)).2
    (four_le oi (stack_mem oi hh _ empty_mem_omega) oj (stack_mem oi oj _ empty_mem_omega)
      hd hm hh hm (((isOrd_of_mem_omega oi).mem_succ_iff (isOrd_of_mem_omega hd)).1 hi)
      (bound h (mem_succ.2 (.inr rfl))) (((isOrd_of_mem_omega oj).mem_succ_iff
        (isOrd_of_mem_omega hh)).1 hj) (bound j hj))

theorem view_exact (hh : h ∈ (omega : V)) (hd : d ∈ (omega : V)) (hi : i ∈ succ d)
    (hj : j ∈ succ h) {r y : V} (hr : r ∈ states i) (hy : y ∈ (omega : V)) :
    ViewAt h d (four i (suffix i h r ∅) j y) ↔ y = suffix i j r ∅ := by
  refine ⟨?_,fun e => ⟨i,hi,r,hr,j,hj,by rw [e]⟩⟩
  rintro ⟨k,hk,p,hp,l,hl,eq⟩
  have oi := mem_omega_subset (succ_mem_omega hd) _ hi
  have ok := mem_omega_subset (succ_mem_omega hd) _ hk
  have oj := mem_omega_subset (succ_mem_omega hh) _ hj
  have ol := mem_omega_subset (succ_mem_omega hh) _ hl
  obtain ⟨rfl,e,rfl,g⟩ := four_inj oi (stack_mem oi hh (app r h) empty_mem_omega) oj hy
    ok (stack_mem ok hh (app p h) empty_mem_omega) ol
      (stack_mem ok ol (app p l) empty_mem_omega) eq
  have sub : succ j ⊆ succ h := by
    intro z hz
    rcases mem_succ.1 hz with hz|rfl
    · exact (isOrd_of_mem_omega hh).succ.trans hz hj
    exact hj
  exact g.trans (restrict_suffix oi hh oj sub hr hp e).symm

def FullSuffix (d h : NatObj V) (r : V) : NatObj V :=
  ⟨suffix d.val h.val r ∅,stack_mem d.mem h.mem _ empty_mem_omega⟩

/-- H is chosen independently of capacity, L, J, the current tail length
and the state. Only the true positions below the horizon are queried. -/
theorem shared_view (h d : NatObj V) :
    ∃ H : NatObj V, ∀ cap L J i : NatObj V, i ≤ d → ∀ r, r ∈ states i.val →
      Reads ⟨next h,cap,i,L,J,H⟩ (FullSuffix i h r) r := by
  obtain ⟨H,hH,read⟩ := view_table h.mem d.mem
  refine ⟨⟨H,hH⟩,?_⟩
  intro cap L J i hi r hr j hj Y
  have e := (read _ (four_mem i.mem (FullSuffix i h r).mem j.mem Y.mem)).trans
    (view_exact h.mem d.mem ((i.ord.mem_succ_iff d.ord).2 hi) hj hr Y.mem)
  exact (digit_true ⟨H,hH⟩ ((probe V).pack [i,FullSuffix i h r,j,Y])).trans e

end
end ReplaySteel.Internal.Numerals
