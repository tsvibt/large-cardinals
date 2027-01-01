module
public import Replay.Countermodel

@[expose] public section

/-! Quantitative transfer through one certified horizon. The input can
range up to any fixed iterate of exponentiation on the budget. The same
witness stays below the horizon after every standard number of iterations. -/
set_option autoImplicit false
namespace Replay.Host
open Logic Product.Family

variable {X : Type}

def tower (R : Probe X) : ℕ → X → X
  | 0, x => x
  | r+1, x => R.exp (tower R r x)

variable [LinearOrder X] {R : Probe X} {B : Binary R} {K V : X}

theorem Probe.Cut.tower_mem {I : X → Prop} (C : R.Cut I) {x : X} (hx : I x) (r : ℕ) :
    I (tower R r x) := by
  induction r with
  | zero => exact hx
  | succ r ih => exact C.exp _ ih

variable [Countable X]

theorem certificate_all_bounds {F : Format B} (h : R.Laws) (ind : B.Induction)
    (big : h.fuel.Large K) (hv : F.valid K V)
    (φ : ArForm) (hp : Two.Provable (TheoryAt F.d) φ.piTwo)
    (r : ℕ) (a : X) (ha : a ≤ tower R r K) :
    ∃ b, (∀ s : ℕ, tower R s b < F.N) ∧ φ.sat R.ops [b,a] := by
  obtain ⟨I,C,hk,hn,hm⟩ := certificate_cut h ind big hv
  obtain ⟨b,hb⟩ := C.model.transfer C.inclusion φ hp hm a ⟨_,C.tower_mem hk r⟩ ha
  exact ⟨b.val, fun s => hn _ (C.tower_mem b.property s), hb⟩

theorem certificate_bound {F : Format B} (h : R.Laws) (ind : B.Induction)
    (big : h.fuel.Large K) (hv : F.valid K V)
    (φ : ArForm) (hp : Two.Provable (TheoryAt F.d) φ.piTwo)
    (r : ℕ) (a : X) (ha : a ≤ tower R r K) :
    ∃ b, tower R r b < F.N ∧ φ.sat R.ops [b,a] := by
  obtain ⟨b,ht,hb⟩ := certificate_all_bounds h ind big hv φ hp r a ha
  exact ⟨b,ht r,hb⟩

end Replay.Host
