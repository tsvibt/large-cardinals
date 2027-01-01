module
public import Replay.PASubst
public import Replay.ArithmeticMatrix

@[expose] public section

/-! The truth of a formula from the ordinary arithmetic language
is independent of any extra operations on its host. In particular
the totality conclusion has this property before any translation. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith Product.Family
variable {X : Type} {A R : Probe X}

theorem PureTm.raw_congr {t : Tm Empty} (ht : PureTm t)
    (he : A.ops = R.ops) (a b : X → X → X) (ρ : ℕ → X) :
    Tm.raw A a ρ t = Tm.raw R b ρ t := by
  induction t with
  | var => rfl
  | zero => exact congrArg Operations.base he
  | next _ ih => rw [Tm.raw,Tm.raw,he,ih ht]
  | add _ _ ih jh | mul _ _ ih jh => rw [Tm.raw,Tm.raw,he,ih ht.1,jh ht.2]
  | param | power | key | dec => exact ht.elim

theorem Pure.raw_congr [LinearOrder X] {p : Fm Empty} (hp : Pure p)
    (he : A.ops = R.ops) (a b : X → X → X) (ρ : ℕ → X) :
    Fm.raw A a ρ p ↔ Fm.raw R b ρ p := by
  induction p generalizing ρ with
  | lt | eq =>
    rw [Fm.raw,Fm.raw,hp.1.raw_congr he a b,hp.2.raw_congr he a b]
  | bit | same => exact hp.elim
  | neg _ ih => exact not_congr (ih hp ρ)
  | conj _ _ ih jh => exact and_congr (ih hp.1 ρ) (jh hp.2 ρ)
  | imp _ _ ih jh => exact imp_congr (ih hp.1 ρ) (jh hp.2 ρ)
  | all _ ih => exact forall_congr' fun x => ih hp (push x ρ)
  | ex _ ih => exact exists_congr fun x => ih hp (push x ρ)

variable {ts : List (Tm Empty)}

theorem pure_arTerm (ht : ∀ t ∈ ts, PureTm t) (t : ArTerm) : PureTm (arTerm ts t) := by
  induction t with
  | var i =>
    by_cases hi : i < ts.length
    · simpa only [arTerm,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
        Option.getD_some] using ht ts[i] (List.getElem_mem hi)
    simp only [arTerm,List.getD_eq_getElem?_getD,List.getElem?_eq_none (le_of_not_gt hi),
      Option.getD_none,PureTm]
  | zero => trivial
  | succ _ ih => exact ih
  | add _ _ ih jh | mul _ _ ih jh => exact ⟨ih,jh⟩

theorem pure_arForm (ht : ∀ t ∈ ts, PureTm t) (φ : ArForm) : Pure (arForm ts φ) := by
  induction φ generalizing ts with
  | eq s t => exact ⟨pure_arTerm ht s,pure_arTerm ht t⟩
  | le s t => exact ⟨pure_arTerm ht t,pure_arTerm ht s⟩
  | neg _ ih => exact ih ht
  | conj _ _ ih jh => exact ⟨ih ht,jh ht⟩
  | bex t φ ih =>
    refine ⟨⟨(pure_arTerm ht t).up,trivial⟩,ih ?_⟩
    simp only [List.forall_mem_cons,List.forall_mem_map]
    exact ⟨trivial,fun x hx => (ht x hx).up⟩

theorem pure_total (φ : ArForm) : Pure (total φ) :=
  pure_arForm (ts := [.var 0,.var 1]) (by simp [PureTm]) φ

variable (R) (a : X → X → X) (ρ : ℕ → X)

theorem raw_arTerm (ts : List (Tm Empty)) (t : ArTerm) :
    Tm.raw R a ρ (arTerm ts t) = t.eval R.ops (ts.map (Tm.raw R a ρ)) := by
  induction t with
  | var i => exact (getD_map (Tm.raw R a ρ) ts i .zero).symm
  | zero => rfl
  | succ t ih => exact congrArg R.ops.next ih
  | add s t ih jh => exact congrArg₂ R.ops.plus ih jh
  | mul s t ih jh => exact congrArg₂ R.ops.times ih jh

variable [LinearOrder X]

theorem raw_arForm (ts : List (Tm Empty)) (φ : ArForm) :
    Fm.raw R a ρ (arForm ts φ) ↔ φ.sat R.ops (ts.map (Tm.raw R a ρ)) := by
  induction φ generalizing ρ ts with
  | eq s t | le s t => simp only [arForm,Fm.raw,raw_arTerm,ArForm.sat,not_lt]
  | neg φ ih => exact not_congr (ih ρ ts)
  | conj φ ψ ih jh => exact and_congr (ih ρ ts) (jh ρ ts)
  | bex t φ ih =>
    simp only [arForm,Fm.raw,ArForm.sat,ih,raw_up,raw_arTerm,Tm.raw,
      List.map_cons,List.map_map,Function.comp_def,push,not_lt]

theorem raw_total (φ : ArForm) :
    Fm.raw R a ρ (total φ) ↔ ∀ x : X, ∃ y : X, φ.sat R.ops [y,x] := by
  simp only [total,Fm.raw,raw_arForm,List.map_cons,List.map_nil,Tm.raw,push]

end Replay.Host.PA
