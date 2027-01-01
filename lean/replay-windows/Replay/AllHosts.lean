module
public import Replay.Transport
public import Replay.StandardIso
public import Replay.ProjectGame
public import Replay.DecodeGame
public import Replay.CertificateForm
public import Replay.Reflection

@[expose] public section

/-! Remove the nonstandardness hypothesis in semantic reflection.
The other case uses the old standard-model proof, after projecting
the numerical game and transporting along the numeral isomorphism. -/
set_option autoImplicit false
namespace Replay.Host
open Logic Product.Family

variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R}
  {d k n cap V : ℕ}

noncomputable def StandardIso.coding (f : StandardIso B) : CodingIso standardBinary B where
  e := f.e
  zero := f.base.symm
  next i := (f.next i).symm
  pair i j := by
    change R.ops.plus (R.ops.times (R.ops.plus (f.e i) (f.e j))
      (R.ops.plus (f.e i) (f.e j))) (f.e i) = f.e ((i+j)*(i+j)+i)
    rw [← f.plus,← f.times,← f.plus]
  key := f.key
  bit := f.digit

theorem standard_q (hv : (Format.mk (B := standardBinary) n cap d).valid k V) :
    q d k n := by
  exact q_of_unfolds (standardBinary.launch standardInduction standardLaws n d)
    standard.digit standardLaws.fuel d n k (Natural.word n) (Natural.table d n)
    (Natural.policy n) (Natural.word_onto n) (Natural.table_onto d n) (fun _ _ => rfl)
    (fun p a w => ⟨rfl,rfl,rfl,Natural.launch_decode d n p a w⟩)
    rfl _ (Format.unfolds hv standardInduction standardLaws)
    (Format.initial hv standardInduction standardLaws)

theorem standard_Qd (hq : standardBinary.CertQ d) : Qd d := by
  intro k hk
  obtain ⟨n,c,v,hn,hv⟩ := hq k hk
  exact ⟨n,hn,standard_q hv⟩

theorem all_hosts_fixed [Countable X] (h : R.Laws) (ind : B.Induction) (hq : B.CertQ d)
    (φ : ArForm) (hp : Two.Provable (TheoryAt d) φ.piTwo) :
    ∀ a : X, ∃ b : X, φ.sat R.ops [b,a] := by
  by_cases ns : ∃ k, h.fuel.Large k
  · exact fixed_countermodel h ind ns hq φ hp
  let f := B.standardIso h ns
  have hq' := standard_Qd ((f.coding.cert_iff d).mp hq)
  intro a
  obtain ⟨n,rfl⟩ := f.e.surjective a
  obtain ⟨b,hb⟩ := fixed_reflection hq' φ hp n
  exact ⟨f.e b,(f.initial.absolute φ [b,n]).mp hb⟩

/-- One depth per external derivation, uniform in the countable
arithmetic host and in the possibly nonstandard input. -/
theorem all_hosts_lower (φ : ArForm) (hp : Two.Provable Theory φ.piTwo) :
    ∃ d, ∀ (Y : Type) [LinearOrder Y] [Countable Y] {S : Probe Y} (D : Binary S),
      S.Laws → D.Induction → D.CertQ d → ∀ a : Y, ∃ b : Y, φ.sat S.ops [b,a] := by
  obtain ⟨d,hd⟩ := proof_depth hp
  exact ⟨d,fun _ _ _ _ _ h ind hq => all_hosts_fixed h ind hq φ hd⟩

end Replay.Host
