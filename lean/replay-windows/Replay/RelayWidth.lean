module
public import Replay.RelayExclusion

@[expose] public section

/-! Direct feedback with a prescribed lower bound on the depth. We
can restrict to a fixed depth, or use any sufficiently deep challenge
even when depth and budget vary independently. -/
set_option autoImplicit false
namespace Replay.Host.Arith.Width
open Product.Family Logic

def depth (fixed : Bool) (d : ℕ) : Fm Empty :=
  if fixed then .eq (.var 0) (num d) else .neg (.lt (.var 0) (num d))

def test : Fm Empty := Relay.win (.var 0) (.var 2) (.var 1)

def cofinal (fixed : Bool) (d : ℕ) : Fm Empty :=
  .all (.ex (.conj (.lt (.var 1) (.var 0))
    (.ex (.conj (.lt (.var 1) (.var 0)) (.ex (.conj (depth fixed d) test))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem test_arity : test.arity = 3 := by decide +kernel

theorem closed (fixed : Bool) (d : ℕ) : (cofinal fixed d).arity = 0 := by
  cases fixed <;> simp [cofinal,depth,Fm.arity,test_arity,Tm.arity,PA.arity_num]

variable {X : Type} [LinearOrder X] {R : Probe X} (B : Binary R) (ρ : ℕ → X)

theorem eval_test :
    Fm.eval B Empty.elim ρ test ↔ Host.Relay.Full.win B (ρ 0) (ρ 2) (ρ 1) :=
  Relay.eval_win B ρ _ _ _

theorem eval_cofinal (fixed : Bool) (d : ℕ) :
    Fm.eval B Empty.elim ρ (cofinal fixed d) ↔
      ∀ a, ∃ K, a < K ∧ ∃ N, K < N ∧ ∃ D,
        (if fixed then D = Format.num R d else Format.num R d ≤ D) ∧
          Host.Relay.Full.win B D K N := by
  cases fixed <;>
    simp [cofinal,depth,Fm.eval,eval_test,eval_num,Tm.eval,push]

theorem standard_iff (ρ : ℕ → ℕ) (fixed : Bool) (d : ℕ) :
    Fm.eval standardBinary Empty.elim ρ (cofinal fixed d) ↔ RWd d := by
  rw [eval_cofinal,Natural.standard_num]
  constructor
  · intro h k _
    obtain ⟨K,hk,N,hn,D,hd,w⟩ := h k
    have le : d ≤ D := by cases fixed; exact hd; exact le_of_eq (Eq.symm hd)
    exact ⟨N,hk.trans hn,rw_weaken le hk.le ((Host.Relay.win_iff hn.le).mp w)⟩
  intro h a
  obtain ⟨n,hn,w⟩ := h (a+1) (Nat.zero_lt_succ a)
  exact ⟨_,Nat.lt_succ_self _,n,hn,d,by cases fixed <;> simp,(Host.Relay.win_iff hn.le).mpr w⟩

theorem diagonal (d : ℕ) : Derivable (.imp Relay.often (cofinal false d)) := by
  apply complete
  intro Y ord count A C laws ind
  rw [Fm.eval,Relay.eval_often,eval_cofinal]
  intro h a
  obtain ⟨K,hk,N,hn,w⟩ := h (max a (Format.num A d))
  exact ⟨K,(le_max_left _ _).trans_lt hk,N,hn,K,(le_max_right _ _).trans hk.le,w⟩

theorem widen (d : ℕ) : Derivable (.imp (cofinal true d) (cofinal false d)) := by
  apply complete
  intro Y ord count A C laws ind
  rw [Fm.eval,eval_cofinal,eval_cofinal]
  intro h a
  obtain ⟨K,hk,N,hn,D,hd,w⟩ := h a
  exact ⟨K,hk,N,hn,D,le_of_eq (Eq.symm hd),w⟩

/-- Under the binders the stack starts with D,N,K. -/
def exclude (d r : ℕ) (p : ArForm) : Fm Empty :=
  let win := Fm.conj (.lt (.var 2) (.var 1)) (.conj (depth false d) test)
  let bad := Fm.ex (.conj (.neg (.lt (towerTerm r (.var 3)) (.var 0))) (arForm [.var 0] p))
  .all (.all (.imp win (.neg bad)))

theorem eval_exclude (d r : ℕ) (p : ArForm) :
    Fm.eval B Empty.elim ρ (exclude d r p) ↔
      ∀ N D, ρ 0 < N ∧ Format.num R d ≤ D ∧ Host.Relay.Full.win B D (ρ 0) N →
        ¬ ∃ z, z ≤ tower R r (ρ 0) ∧ p.sat R.ops [z] := by
  simp only [exclude,depth,Fm.eval,eval_test,eval_num,eval_towerTerm,eval_arForm,Tm.eval,
    List.map_cons,List.map_nil,push,not_lt,Bool.false_eq_true,↓reduceIte]

def ExcludesAt (d : ℕ) (p : ArForm) : Prop :=
  ∀ {Y S : Type} [LinearOrder Y] (M : Model Y S), M.Basic →
    (∀ q, TheoryAt d q → ∀ ns ss, M.eval q ns ss) → ¬ ∃ x, p.sat M.ops [x]

variable {p : ArForm} {d : ℕ}

theorem exclusion (h : ExcludesAt d p) (r : ℕ) :
    ∃ m, Derivable (eventuallyAbove m (exclude d r p)) := by
  apply threshold
  intro Y ord count A C laws ind K big
  rw [eval_exclude]
  rintro N D ⟨hn,hd,w⟩ ⟨z,hz,code⟩
  obtain ⟨I,M,hk,_,hm⟩ := Host.Relay.cuts_at laws ind big w hd hn
  let y : Subtype I := ⟨z,M.down _ _ (M.tower_mem hk r) hz⟩
  exact h M.model M.basic hm ⟨y,(M.inclusion.absolute p [y]).mpr code⟩

theorem noCode (h : ExcludesAt d p) (fixed : Bool) :
    Derivable (.imp (cofinal fixed d) (Relay.noCode p)) := by
  obtain ⟨m,proof⟩ := exclusion h 0
  apply complete
  intro Y ord count A C laws ind
  rw [Fm.eval,eval_cofinal,Relay.eval_noCode]
  rintro hw ⟨x,hx⟩
  obtain ⟨K,hk,N,hn,D,hd,w⟩ := hw (max x (laws.fuel.numeral m))
  have le : Format.num A d ≤ D := by cases fixed; exact hd; exact le_of_eq (Eq.symm hd)
  have use := proof.sound C laws ind
  rw [eventuallyAbove,Fm.eval] at use
  specialize use K
  rw [Fm.eval,eval_above C laws,eval_exclude] at use
  exact use ((le_max_right _ _).trans_lt hk) N D ⟨hn,le,w⟩ ⟨x,(le_max_left _ _).trans hk.le,hx⟩


/-- A single free budget. D and N are independent of it. -/
def bounds (d r s : ℕ) (p : ArForm) : Fm Empty :=
  let win := Fm.conj (.lt (.var 2) (.var 1)) (.conj (depth false d) test)
  let input := Fm.neg (.lt (towerTerm r (.var 3)) (.var 0))
  let result := Fm.conj (.lt (towerTerm s (.var 0)) (.var 3)) (arForm [.var 0,.var 1] p)
  .all (.all (.imp win (.all (.imp input (.ex result)))))

theorem eval_bounds (d r s : ℕ) (p : ArForm) :
    Fm.eval B Empty.elim ρ (bounds d r s p) ↔
      ∀ N D, ρ 0 < N ∧ Format.num R d ≤ D ∧ Host.Relay.Full.win B D (ρ 0) N →
        ∀ x, x ≤ tower R r (ρ 0) → ∃ y, tower R s y < N ∧ p.sat R.ops [y,x] := by
  simp only [bounds,depth,Fm.eval,eval_test,eval_num,eval_towerTerm,eval_arForm,Tm.eval,
    List.map_cons,List.map_nil,push,not_lt,Bool.false_eq_true,↓reduceIte]

theorem quantitative (h : Two.Provable (TheoryAt d) p.piTwo) (r s : ℕ) :
    ∃ m, Derivable (eventuallyAbove m (bounds d r s p)) := by
  apply threshold
  intro Y ord count A C laws ind K big
  rw [eval_bounds]
  rintro N D ⟨hn,hd,w⟩ x hx
  obtain ⟨I,M,hk,below,hm⟩ := Host.Relay.cuts_at laws ind big w hd hn
  obtain ⟨y,hy⟩ := M.model.transfer M.inclusion p h hm x ⟨_,M.tower_mem hk r⟩ hx
  exact ⟨y.val,below _ (M.tower_mem y.property s),hy⟩

theorem lower (h : Two.Provable (TheoryAt d) p.piTwo) (fixed : Bool) :
    Derivable (.imp (cofinal fixed d) (total p)) := by
  obtain ⟨m,proof⟩ := quantitative h 0 0
  apply complete
  intro Y ord count A C laws ind
  rw [Fm.eval,eval_cofinal,eval_total]
  intro hw x
  obtain ⟨K,hk,N,hn,D,hd,w⟩ := hw (max x (laws.fuel.numeral m))
  have le : Format.num A d ≤ D := by cases fixed; exact hd; exact le_of_eq (Eq.symm hd)
  have use := proof.sound C laws ind
  rw [eventuallyAbove,Fm.eval] at use
  specialize use K
  rw [Fm.eval,eval_above C laws,eval_bounds] at use
  obtain ⟨y,_,hy⟩ := use ((le_max_right _ _).trans_lt hk) N D ⟨hn,le,w⟩ x
    ((le_max_left _ _).trans hk.le)
  exact ⟨y,hy⟩

end Replay.Host.Arith.Width

namespace Replay.Host.PA
open Arith Logic Product.Family

/-- Cofinal successful budgets. The fixed flag requires equality of
the game depth to d. Otherwise any depth at least d is accepted. -/
def feedbackAt (fixed : Bool) (d : ℕ) : Fm Empty := translate (Width.cofinal fixed d)

theorem feedbackAt_closed (fixed : Bool) (d : ℕ) :
    Pure (feedbackAt fixed d) ∧ (feedbackAt fixed d).arity = 0 :=
  ⟨pure_translate _,Nat.eq_zero_of_le_zero
    ((arity_translate _).trans (Width.closed fixed d).le)⟩

theorem feedbackAt_standard (ρ : ℕ → ℕ) (fixed : Bool) (d : ℕ) :
    Fm.raw standard standardBinary.key ρ (feedbackAt fixed d) ↔ RWd d := by
  rw [feedbackAt,raw_translate standardLaws (standardScheme standardBinary rfl rfl),
    Width.standard_iff]

theorem feedbackAt_of_often (d : ℕ) : Derivable (.imp feedbackOften (feedbackAt false d)) :=
  (translate_iff _).mpr (Width.diagonal d)

theorem feedbackAt_widen (d : ℕ) :
    Derivable (.imp (feedbackAt true d) (feedbackAt false d)) :=
  (translate_iff _).mpr (Width.widen d)

variable {p : ArForm} {d : ℕ}

theorem feedbackAt_lower (h : Two.Provable (TheoryAt d) p.piTwo) (fixed : Bool) :
    Derivable (.imp (feedbackAt fixed d) (total p)) :=
  transfer_imp (pure_total p) (Width.lower h fixed)

theorem feedbackAt_bound (h : Two.Provable (TheoryAt d) p.piTwo) (r s : ℕ) :
    ∃ m, Derivable (translate (eventuallyAbove m (Width.bounds d r s p))) := by
  obtain ⟨m,q⟩ := Width.quantitative h r s
  exact ⟨m,(translate_iff _).mpr q⟩

theorem feedbackAt_noCode (h : Width.ExcludesAt d p) (fixed : Bool) :
    Derivable (.imp (feedbackAt fixed d) (Arith.Relay.noCode p)) :=
  transfer_imp (noCode_closed p).1 (Width.noCode h fixed)

theorem feedbackAt_exclusion (h : Width.ExcludesAt d p) (r : ℕ) :
    ∃ m, Derivable (translate (eventuallyAbove m (Width.exclude d r p))) := by
  obtain ⟨m,q⟩ := Width.exclusion h r
  exact ⟨m,(translate_iff _).mpr q⟩

end Replay.Host.PA
