module
public import Replay.PAGraphs
public import Replay.PAPower
public import Replay.PASemiring
public import Replay.PAScheme
public import Replay.Parameters

@[expose] public section

/-! A definitional expansion on the *same* arithmetic domain. All four
graphs are independent of the host. Induction over formulas using the
expanded vocabulary follows by translating the formula first. -/
set_option autoImplicit false
namespace Replay.Host.PA
open Arith

namespace GraphDefs

def beta (a b i r : Tm Empty) : Fm Empty :=
  let m := Tm.next (.mul (.next i) b)
  .conj (.lt r m) (.ex (.eq a.up (.add (.mul (.var 0) m.up) r.up)))

/-- The two arguments are the length and the value at that length.
The first two existential quantifiers bind the beta code. -/
def power : Fm Empty :=
  let start := beta (.var 1) (.var 0) .zero (.next .zero)
  let finish := beta (.var 1) (.var 0) (.var 2) (.var 3)
  let curr := beta (.var 3) (.var 2) (.var 1) (.var 0)
  let next := beta (.var 3) (.var 2) (.next (.var 1)) (.add (.var 0) (.var 0))
  let steps := Fm.all (.imp (.lt (.var 0) (.var 3)) (.all (.imp curr next)))
  .ex (.ex (.conj (.conj start steps) finish))

theorem pure_power : Pure power := by
  simp only [power,beta,Pure,PureTm,Tm.up,and_self]

variable {X : Type} [CommSemiring X] [LinearOrder X] {A : Probe X} {a : X → X → X}

theorem raw_beta (ho : A.ops = ops X) (ρ : ℕ → X) (u b i r : Tm Empty) :
    Fm.raw A a ρ (beta u b i r) ↔
      Beta (u.raw A a ρ) (b.raw A a ρ) (i.raw A a ρ) (r.raw A a ρ) := by
  simp only [beta,Fm.raw,Tm.raw,raw_up,push,ho,ops,Beta,Rem]

theorem raw_power (ho : A.ops = ops X) (a : X → X → X) (ρ : ℕ → X) :
    Fm.raw A a ρ power ↔ ExpGraph (ρ 0) (ρ 1) := by
  simp only [power,Fm.raw,raw_beta ho,Tm.raw,push,ho,ops,zero_add,ExpGraph,Doubling]

end GraphDefs

def definitions : Graphs := graphs GraphDefs.power GraphDefs.pure_power

def translate (p : Fm Empty) : Fm Empty := definitions.translate p

theorem pure_translate (p : Fm Empty) : Pure (translate p) := definitions.pure_translate _

variable {X : Type} [LinearOrder X] {A R : Probe X} {a : X → X → X} {B : Binary R}

theorem lift_induction {g : Graphs} (j : g.Interprets A a B) (ind : Scheme A a) :
    Arith.Scheme B := by
  intro p ρ
  have i := ind (g.translate p) (g.pure_translate p) ρ
  simp only [j.eval,j.same] at i
  exact i

/-- A countable PA model, including a model with a nonstandard
counterexample, admits the required binary expansion. -/
theorem expand [Countable X] (h : Basic A.ops) (ind : Scheme A a) :
    ∃ (R : Probe X) (B : Binary R),
      R.Laws ∧ Arith.Scheme B ∧ definitions.Interprets A a B := by
  obtain ⟨ring,ordered,disc,ho⟩ := semiring h ind
  let i := ind.induction ho
  let E := powers i
  have j : definitions.Interprets A a (E.binary i) :=
    graphs_correct E i ho GraphDefs.pure_power
      (fun ρ => (GraphDefs.raw_power ho a ρ).trans (exp_iff i _ _))
  exact ⟨E.probe,E.binary i,E.laws i,lift_induction j ind,j⟩

end Replay.Host.PA
