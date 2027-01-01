module
public import ReplaySteel.AppendTable

@[expose] public section
/-! Exact numerical readings for the three uniform tables. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals.Tables
open ReplaySteel.Internal.Finite
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V] {h : NatObj V} {U : Uniform.Spec (NatObj V)}
  (t : Tables h U)

include t

theorem rep_iff (i Z : NatObj V) :
    Uniform.rep (binary V) U i Z ↔ i ≤ U.D ∧
      ∃ r, r ∈ states i.val ∧ Z.val = suffix i.val h.val r ∅ := by
  have e : Uniform.rep (binary V) U i Z ↔ RepAt h.val U.D.val (two i.val Z.val) :=
    (digit_true U.L ((probe V).pack [i,Z])).trans
      (t.rep _ (pair_mem i.mem (pair_mem Z.mem empty_mem_omega)))
  rw [e]
  constructor
  · rintro ⟨l,hl,r,hr,eq⟩
    have ol := mem_omega_subset (succ_mem_omega U.D.mem) _ hl
    have m := suffix_mem ol h.mem r
    obtain ⟨rfl,f⟩ := pair_inj i.mem (pair_mem Z.mem empty_mem_omega)
      ol (pair_mem m empty_mem_omega) eq
    exact ⟨(i.ord.mem_succ_iff U.D.ord).1 hl,r,hr,
      (pair_inj Z.mem empty_mem_omega m empty_mem_omega f).1⟩
  rintro ⟨le,r,hr,eq⟩
  exact ⟨_,(i.ord.mem_succ_iff U.D.ord).2 le,r,hr,by rw [eq]⟩

theorem add_iff (i Z w Y : NatObj V) :
    Uniform.add (binary V) U i Z w Y ↔ i ≤ U.D ∧
      ∃ r, r ∈ states i.val ∧ Z.val = suffix i.val h.val r ∅ ∧
        Y.val = appended i.val h.val r w.val := by
  unfold Uniform.add
  rw [t.horizon]
  have e : (probe V).digit U.J ((probe V).pack [i,Z,prefixKey w (next h),Y]) = true ↔
      Bit U.J.val (four i.val Z.val (prefixNumber w.val h.val) Y.val) := digit_true _ _
  rw [show (binary V).key w (next h) = prefixKey w (next h) from rfl,e,
    t.append _ (four_mem i.mem Z.mem (prefix_mem h.mem w.val) Y.mem)]
  constructor
  · rintro ⟨l,hl,r,hr,x,_,eq⟩
    have ol := mem_omega_subset (succ_mem_omega U.D.mem) _ hl
    have m : appended l h.val r x ∈ (omega : V) := by
      rw [appended_eq ol h.mem]
      exact suffix_mem (succ_mem_omega ol) h.mem _
    obtain ⟨rfl,f,g,k⟩ := four_inj i.mem Z.mem (prefix_mem h.mem w.val) Y.mem ol
      (suffix_mem ol h.mem r) (prefix_mem h.mem x) m eq
    refine ⟨(i.ord.mem_succ_iff U.D.ord).1 hl,r,hr,f,?_⟩
    rw [k,appended,appended,g]
  rintro ⟨le,r,hr,eq,g⟩
  exact ⟨_,(i.ord.mem_succ_iff U.D.ord).2 le,r,hr,w.val,w.mem,by rw [eq,g]⟩

theorem view_iff (i Z j Y : NatObj V) :
    Uniform.view (binary V) U i Z j Y ↔ i ≤ U.D ∧ j < next h ∧
      ∃ r, r ∈ states i.val ∧ Z.val = suffix i.val h.val r ∅ ∧
        Y.val = suffix i.val j.val r ∅ := by
  have e : Uniform.view (binary V) U i Z j Y ↔
      Bit U.H.val (four i.val Z.val j.val Y.val) := digit_true _ _
  rw [e,t.view _ (four_mem i.mem Z.mem j.mem Y.mem)]
  constructor
  · rintro ⟨l,hl,r,hr,x,hx,eq⟩
    have ol := mem_omega_subset (succ_mem_omega U.D.mem) _ hl
    have ox := mem_omega_subset (succ_mem_omega h.mem) _ hx
    obtain ⟨rfl,f,rfl,k⟩ := four_inj i.mem Z.mem j.mem Y.mem ol
      (suffix_mem ol h.mem r) ox (suffix_mem ol ox r) eq
    exact ⟨(i.ord.mem_succ_iff U.D.ord).1 hl,hx,r,hr,f,k⟩
  rintro ⟨le,hj,r,hr,eq,g⟩
  exact ⟨_,(i.ord.mem_succ_iff U.D.ord).2 le,r,hr,j.val,hj,by rw [eq,g]⟩

theorem reads {r : V} (hr : r ∈ states U.D.val) :
    Reads U (FullSuffix U.D h r) r := by
  intro j hj Y
  rw [t.horizon] at hj
  exact (digit_true U.H ((probe V).pack [U.D,FullSuffix U.D h r,j,Y])).trans
    ((t.view _ (four_mem U.D.mem (FullSuffix U.D h r).mem j.mem Y.mem)).trans
      (view_exact h.mem U.D.mem (mem_succ.2 (.inr rfl)) hj hr Y.mem))

theorem append_exact (i w Y : NatObj V) {r : V} (hr : r ∈ states i.val)
    (le : i ≤ U.D) : Uniform.add (binary V) U i (FullSuffix i h r) w Y ↔
      Y.val = suffix (succ i.val) h.val (push r (word omega w.val)) ∅ := by
  rw [t.add_iff,← appended_eq i.mem h.mem]
  constructor
  · rintro ⟨_,p,hp,eq,e⟩
    have a := cancel_restrict i.mem h.mem h.mem (fun _ t => t)
      r p hr hp _ _ empty_mem_omega empty_mem_omega eq
    exact e.trans (a.2 _).symm
  exact fun e => ⟨le,r,hr,rfl,e⟩

end
end ReplaySteel.Internal.Numerals.Tables
