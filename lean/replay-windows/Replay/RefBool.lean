module
public import Replay.RefStandard

@[expose] public section

/-! Executable bounded arithmetic and refutation checking on standard
natural numbers. Decode each line by a remainder and search only the
strictly earlier lines for the two premises. -/
set_option autoImplicit false
namespace Replay.Refutation
open Product.Family

def test (p : ArForm) (vs : List ℕ) : Bool :=
  match p with
  | .eq t u => decide (t.eval natOps vs = u.eval natOps vs)
  | .le t u => decide (t.eval natOps vs ≤ u.eval natOps vs)
  | .neg q => !(test q vs)
  | .conj q r => test q vs && test r vs
  | .bex t q => (List.range (t.eval natOps vs + 1)).any (fun x => test q (x :: vs))

theorem test_iff (p : ArForm) (vs : List ℕ) : test p vs = true ↔ p.sat natOps vs := by
  induction p generalizing vs with
  | eq | le => simp only [test,decide_eq_true_eq,ArForm.sat]
  | neg _ ih => simp only [test,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,ih,ArForm.sat]
  | conj _ _ ih jh => simp only [test,Bool.and_eq_true,ih,jh,ArForm.sat]
  | bex _ _ ih => simp only [test,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,ih,ArForm.sat]

def readCell (s m i : ℕ) : ℕ := s % (1 + (i+1)*m)

private theorem entry_line (s m i : ℕ) : entry natOps s m i (readCell s m i) :=
  entry_iff.mpr (cell_total s m i)

def checkLine (p : ArForm) (s m i : ℕ) : Bool :=
  let x := readCell s m i
  decide (x = 0) || (List.range i).any fun j =>
    (List.range i).any fun k => test p [readCell s m j,readCell s m k,x]

theorem checkLine_iff (p : ArForm) (s m i : ℕ) :
    checkLine p s m i = true ↔ reason natOps p s m i (readCell s m i) := by
  simp only [checkLine,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range,test_iff]
  constructor
  · rintro (h | ⟨j,hj,k,hk,r⟩) ne
    · exact (ne h).elim
    have a := entry_line s m j
    have b := entry_line s m k
    exact ⟨j,hj.le,hj,k,hk.le,hk,_,a.1,_,b.1,a,b,r⟩
  intro h
  by_cases z : readCell s m i = 0
  · exact Or.inl z
  obtain ⟨j,_,hj,k,_,hk,a,_,b,_,ha,hb,r⟩ := h z
  have ea : readCell s m j = a := (entry_iff.mp ha).mod_eq
  have eb : readCell s m k = b := (entry_iff.mp hb).mod_eq
  exact Or.inr ⟨j,hj,k,hk,by rw [ea,eb]; exact r⟩

/-- The last index is inclusive. Reject unless the final line is one. -/
def checkTape (p : ArForm) (s m n : ℕ) : Bool :=
  decide (readCell s m n = 1) && (List.range (n+1)).all (checkLine p s m)

theorem checkTape_iff (p : ArForm) (s m n : ℕ) :
    checkTape p s m n = true ↔ checked natOps p s m n := by
  simp only [checkTape,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Nat.lt_succ_iff,checkLine_iff]
  constructor
  · rintro ⟨last,h⟩
    refine ⟨entry_iff.mpr (cell_iff_mod.mpr last),?_⟩
    intro i hi x _ hx
    have e : readCell s m i = x := (entry_iff.mp hx).mod_eq
    exact e ▸ h i hi
  rintro ⟨last,h⟩
  exact ⟨(entry_iff.mp last).mod_eq,fun i hi =>
    h i hi _ (entry_line s m i).1 (entry_line s m i)⟩

theorem checkTape_verify (p : ArForm) (s m n : ℕ) :
    checkTape p s m n = test (Code.verify p) [s,m,n] := by
  apply Bool.eq_iff_iff.mpr
  rw [checkTape_iff,test_iff,Code.verify_sat]

theorem checkTape_exists (p : ArForm) :
    (∃ s m n, checkTape p s m n = true) ↔ Derives (rule p natOps) 1 := by
  simp only [checkTape_iff]
  constructor
  · rintro ⟨s,m,n,h⟩
    exact of_checked h
  intro h
  obtain ⟨xs,hxs,one⟩ := derives_iff.mp h
  exact checked_of_lines hxs one

/- The tape (6,2) starts with 0,1. Premise references may coincide,
but a line may never cite itself. -/
example : checkTape (.eq (.var 2) (.succ .zero)) 6 2 1 = true := by decide
example : checkTape (.eq (.var 2) .zero) 6 2 1 = false := by decide
example : checkTape (.eq (.var 0) (.var 2)) 6 2 1 = false := by decide
example : checkTape (.eq (.var 2) (.succ .zero)) 1 2 0 = false := by decide
example : checkTape (.eq (.var 2) (.succ .zero)) 6 2 0 = false := by decide

end Replay.Refutation
