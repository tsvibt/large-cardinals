module
public import Replay.RefCheck
public import Replay.RefLines
public import Replay.RefTape
public import Replay.RelayExclusion

@[expose] public section

/-! Exact standard meaning of the bounded refutation predicate.
Only this direction uses an external finite list of proof lines. -/
set_option autoImplicit false
namespace Replay.Refutation
open Product.Family Host

theorem entry_iff {s m i x : ℕ} : entry natOps s m i x ↔ Cell s m i x := by
  constructor
  · rintro ⟨_,q,_,e,h⟩
    exact ⟨q,e,h⟩
  intro h
  refine ⟨h.le,?_⟩
  obtain ⟨q,e,l⟩ := h
  exact ⟨q,quotient_le e,e,l⟩

theorem pack_bounds (x y : ℕ) : x ≤ pack natOps x y ∧ y ≤ pack natOps x y := by
  change x ≤ (x+y+1)*(x+y+1)+x ∧ y ≤ (x+y+1)*(x+y+1)+x
  rw [Nat.mul_succ]
  omega

theorem of_checked {p : ArForm} {s m n : ℕ} (h : checked natOps p s m n) :
    Derives (rule p natOps) 1 := by
  have ok (i : ℕ) (hi : i ≤ n) (x : ℕ) (hx : entry natOps s m i x) :
      Derives (rule p natOps) x := by
    induction i using Nat.strongRecOn generalizing x with
    | ind i ih =>
      by_cases e : x = 0
      · exact e.symm ▸ Derives.zero
      obtain ⟨j,hj,lj,k,hk,lk,a,_,b,_,ha,hb,r⟩ := h.2 i hi x hx.1 hx e
      exact .step (ih j lj (hj.trans hi) a ha) (ih k lk (hk.trans hi) b hb) r
  exact ok n le_rfl 1 h.1

theorem checked_of_lines {p : ArForm} {xs : List ℕ} (h : Lines (rule p natOps) xs)
    (last : 1 ∈ xs) : ∃ s m n, checked natOps p s m n := by
  obtain ⟨s,m,t⟩ := tape xs
  obtain ⟨n,hn,one⟩ := List.mem_iff_getElem.mp last
  refine ⟨s,m,n,entry_iff.mpr (show Cell s m n 1 from one ▸ t n hn),?_⟩
  intro i hi x _ hx ne
  have l := hi.trans_lt hn
  have e := cell_unique (entry_iff.mp hx) (t i l)
  rcases h i l with hz|⟨j,k,hj,hk,r⟩
  · exact (ne (e.trans hz)).elim
  obtain ⟨u,v⟩ := And.intro (t j (hj.trans l)) (t k (hk.trans l))
  exact ⟨j,hj.le,hj,k,hk.le,hk,_,u.le,_,v.le,entry_iff.mpr u,entry_iff.mpr v,e.symm ▸ r⟩

theorem exists_iff (p : ArForm) :
    (∃ z, (refutes p).sat natOps [z]) ↔ Derives (rule p natOps) 1 := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨s,_,m,_,n,_,_,ok⟩ := (refutes_sat natOps p z).mp h
    exact of_checked ok
  intro h
  obtain ⟨xs,hl,last⟩ := derives_iff.mp h
  obtain ⟨s,m,n,ok⟩ := checked_of_lines hl last
  have b := pack_bounds s (pack natOps m n)
  have c := pack_bounds m n
  exact ⟨_,(refutes_sat natOps p _).mpr
    ⟨s,b.1,m,c.1.trans b.2,n,c.2.trans b.2,rfl,ok⟩⟩

def consistency (p : ArForm) : Arith.Fm Empty := Arith.Relay.noCode (refutes p)

theorem consistency_closed (p : ArForm) : PA.Pure (consistency p) ∧ (consistency p).arity = 0 :=
  PA.noCode_closed _

theorem consistency_standard (p : ArForm) (ρ : ℕ → ℕ) :
    Arith.Fm.raw standard standardBinary.key ρ (consistency p) ↔
      ¬ Derives (rule p natOps) 1 := by
  rw [consistency,Arith.Fm.raw_eval,Arith.Relay.eval_noCode]
  exact not_congr (exists_iff p)

theorem coding_standard {A : Type} {ax : A → Prop} {step : A → A → A → Prop}
    {bot : A} {p : ArForm} (C : Coding ax step (rule p natOps))
    (e : C.code bot = 1) (ρ : ℕ → ℕ) :
    Arith.Fm.raw standard standardBinary.key ρ (consistency p) ↔ ¬ Proof ax step bot := by
  rw [consistency_standard,C.proof_iff,e]

end Replay.Refutation
