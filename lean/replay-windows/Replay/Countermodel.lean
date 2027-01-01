module
public import Replay.HostRecovery
public import Replay.Unfold

@[expose] public section

/-! The countermodel argument. One numerical certificate in the ambient
arithmetic yields an initial segment containing the original input, on
which the axiom fragment of the given derivation holds. -/
set_option autoImplicit false
namespace Replay.Host
open Logic Product.Family

variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R} {K V : X} {d : ℕ}

/-- Fixed-depth registration with a numerical winning certificate.
All quantifiers other than the fixed syntax of the test range over X. -/
def Binary.CertQ (B : Binary R) (d : ℕ) : Prop :=
  ∀ K, R.ops.base < K → ∃ N cap V, K < N ∧ (Format.mk (B := B) N cap d).valid K V

variable [Countable X]

theorem certificate_cut {F : Format B} (h : R.Laws) (ind : B.Induction)
    (big : h.fuel.Large K) (hv : F.valid K V) :
    ∃ (I : X → Prop) (C : R.Cut I), I K ∧ (∀ j, I j → j < F.N) ∧
      ∀ p, TheoryAt F.d p → ∀ ns ss, C.model.eval p ns ss := by
  let _ : Nonempty X := ⟨K⟩
  exact internal_model h ind (B.matrix_table ind h (B.pairing ind h) F.N F.d)
    (Format.internal hv ind h big)

/-- Even a nonstandard a is unchanged in the conclusion. This is
useful with a single specific derivation and a single winning game. -/
theorem certificate_transfer {F : Format B} (h : R.Laws) (ind : B.Induction)
    (big : h.fuel.Large K) (hv : F.valid K V)
    (φ : ArForm) (hp : Two.Provable (TheoryAt F.d) φ.piTwo)
    (a : X) (ha : a ≤ K) : ∃ b < F.N, φ.sat R.ops [b,a] := by
  obtain ⟨I,C,hk,hn,hm⟩ := certificate_cut h ind big hv
  obtain ⟨b,hb⟩ := C.model.transfer C.inclusion φ hp hm a ⟨K,hk⟩ ha
  exact ⟨b.val,hn _ b.property,hb⟩

theorem fixed_countermodel (h : R.Laws) (ind : B.Induction) (ns : ∃ k, h.fuel.Large k)
    (hq : B.CertQ d) (φ : ArForm) (hp : Two.Provable (TheoryAt d) φ.piTwo) :
    ∀ a : X, ∃ b : X, φ.sat R.ops [b,a] := by
  intro a
  obtain ⟨k,hk⟩ := ns
  have big : h.fuel.Large (max a k) := fun i => lt_of_lt_of_le (hk i) (le_max_right _ _)
  obtain ⟨N,cap,V,_,hv⟩ := hq _ (big 0)
  obtain ⟨b,_,hb⟩ := certificate_transfer h ind big hv φ hp a (le_max_left _ _)
  exact ⟨b,hb⟩

/-- Choose d from this proof before choosing even the host structure.
This is a semantic consequence over countable nonstandard hosts. -/
theorem nonstandard_lower (φ : ArForm) (hp : Two.Provable Theory φ.piTwo) :
    ∃ d, ∀ (Y : Type) [LinearOrder Y] [Countable Y] {S : Probe Y} (D : Binary S)
      (h : S.Laws), D.Induction → (∃ k, h.fuel.Large k) → D.CertQ d →
        ∀ a : Y, ∃ b : Y, φ.sat S.ops [b,a] := by
  obtain ⟨d,hd⟩ := proof_depth hp
  exact ⟨d,fun _ _ _ _ _ h ind ns hq => fixed_countermodel h ind ns hq φ hd⟩

end Replay.Host
