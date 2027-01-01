module
public import Replay.RelayDepth
public import Replay.RelayProject
public import Replay.RelayEncode
public import Replay.UniformEncode
public import Replay.Verifier

@[expose] public section

/-! Horizon-preserving equivalence between the numerical feedback
formula and Replay Windows. The comparison here uses no registration
simulation, budget change or padding. -/
set_option autoImplicit false
namespace Replay.Host.Relay

theorem win_iff {d k n : ℕ} (le : k ≤ n) :
    Full.win standardBinary d k n ↔ RWin d k n := by
  constructor
  · intro h F
    obtain ⟨G,rfl⟩ := board_onto d n F
    obtain ⟨cap,L,J,H,V,hv⟩ := h G
    exact sound (Full.to_valid (d := d) standardLaws (Natural.standard_num d).symm hv)
  intro h G
  let c := Natural.cap d n
  obtain ⟨L,J,H,e⟩ := Uniform.encode n c d
  obtain ⟨V,hv⟩ := encode (F := ⟨n,c,d⟩) le_rfl le h G
  exact ⟨c,L,J,H,V,Full.of_valid e hv⟩

theorem verifier {d k n : ℕ} (le : k ≤ n) :
    Full.win standardBinary d k n ↔ Verifier.rwTest d k n = true :=
  (win_iff le).trans (Verifier.rwTest_iff _ _ _).symm

end Replay.Host.Relay
