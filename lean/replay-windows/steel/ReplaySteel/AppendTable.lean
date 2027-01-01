module
public import ReplaySteel.Prepend

@[expose] public section
/-! Numerical table construction for representation and append. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V] {h d i j r : V}

def two (a b : V) := pair a (pair b ∅)

def RepAt (h d t : V) : Prop :=
  ∃ i, i ∈ succ d ∧ ∃ r, r ∈ states i ∧ t = two i (suffix i h r ∅)

def AddAt (h d t : V) : Prop :=
  ∃ i, i ∈ succ d ∧ ∃ r, r ∈ states i ∧ ∃ x, x ∈ (omega : V) ∧
    t = four i (suffix i h r ∅) (prefixNumber x h) (appended i h r x)

theorem rep_table (hh : h ∈ (omega : V)) (hd : d ∈ (omega : V)) :
    ∃ L, L ∈ (omega : V) ∧ ∀ t, t ∈ (omega : V) → (Bit L t ↔ RepAt h d t) := by
  have hm := limit_mem (succ_mem_omega hh) hd
  let B := two d (limit (succ h) d)
  have hb : B ∈ (omega : V) := pair_mem hd (pair_mem hm empty_mem_omega)
  obtain ⟨L,ol,read⟩ := encode (succ_mem_omega hb) (sep (succ B) (RepAt h d))
    (mem_power.2 fun _ t => by rw [mem_sep (by unfold RepAt two pair; prove_def)] at t; exact t.1)
  refine ⟨L,ol,fun t ht => ?_⟩
  rw [read t ht,mem_sep (by unfold RepAt two pair; prove_def)]
  apply and_iff_right_of_imp
  rintro ⟨i,hi,r,_,rfl⟩
  have oi := mem_omega_subset (succ_mem_omega hd) _ hi
  have s := suffix_mem oi hh r
  exact ((isOrd_of_mem_omega ht).mem_succ_iff (isOrd_of_mem_omega hb)).2
    (pair_mono oi (pair_mem s empty_mem_omega) hd (pair_mem hm empty_mem_omega)
      (((isOrd_of_mem_omega oi).mem_succ_iff (isOrd_of_mem_omega hd)).1 hi)
      (pair_mono s empty_mem_omega hm empty_mem_omega (suffix_le hh hd hi _) (fun _ a => a)))

theorem add_table (hh : h ∈ (omega : V)) (hd : d ∈ (omega : V)) :
    ∃ J, J ∈ (omega : V) ∧ ∀ t, t ∈ (omega : V) → (Bit J t ↔ AddAt h d t) := by
  have hn := succ_mem_omega hh
  have hm := limit_mem hn hd
  have hp := pow_mem (succ_mem_omega hn)
  have hq := limit_mem hn (succ_mem_omega hd)
  let B := four d (limit (succ h) d) (powTwo (succ (succ h))) (limit (succ h) (succ d))
  have hb : B ∈ (omega : V) := four_mem hd hm hp hq
  obtain ⟨J,oj,read⟩ := encode (succ_mem_omega hb) (sep (succ B) (AddAt h d))
    (mem_power.2 fun _ t => by rw [mem_sep (by unfold AddAt appended pair; prove_def)] at t; exact t.1)
  refine ⟨J,oj,fun t ht => ?_⟩
  rw [read t ht,mem_sep (by unfold AddAt appended pair; prove_def)]
  apply and_iff_right_of_imp
  rintro ⟨i,hi,r,_,x,_,rfl⟩
  have oi := mem_omega_subset (succ_mem_omega hd) _ hi
  have small : prefixNumber x h ⊆ powTwo (succ (succ h)) := by
    rw [← stream_key hh x]
    exact key_bound hn (mem_succ.2 (.inr rfl)) _
  apply ((isOrd_of_mem_omega ht).mem_succ_iff (isOrd_of_mem_omega hb)).2
  rw [appended_eq oi hh]
  exact four_le oi (suffix_mem oi hh r) (prefix_mem hh x)
    (suffix_mem (succ_mem_omega oi) hh _) hd hm hp hq
    (((isOrd_of_mem_omega oi).mem_succ_iff (isOrd_of_mem_omega hd)).1 hi)
    (suffix_le hh hd hi r) small
    (suffix_le hh (succ_mem_omega hd) ((succ_lt_iff oi (succ_mem_omega hd)).2 hi) _)

structure Tables (h : NatObj V) (U : Uniform.Spec (NatObj V)) : Prop where
  horizon : U.N = next h
  rep : ∀ t, t ∈ (omega : V) → (Bit U.L.val t ↔ RepAt h.val U.D.val t)
  append : ∀ t, t ∈ (omega : V) → (Bit U.J.val t ↔ AddAt h.val U.D.val t)
  view : ∀ t, t ∈ (omega : V) → (Bit U.H.val t ↔ ViewAt h.val U.D.val t)

theorem tables (h d : NatObj V) : ∃ L J H, ∀ cap, Tables h ⟨next h,cap,d,L,J,H⟩ := by
  obtain ⟨L,hl,l⟩ := rep_table h.mem d.mem
  obtain ⟨J,hj,j⟩ := add_table h.mem d.mem
  obtain ⟨H,hh,e⟩ := view_table h.mem d.mem
  exact ⟨⟨_,hl⟩,⟨_,hj⟩,⟨_,hh⟩,fun _ => ⟨rfl,l,j,e⟩⟩

end
end ReplaySteel.Internal.Numerals
