module
public import Replay.RelayVariable
public import Replay.UniformTail

@[expose] public section

/-! Transport the feedback game between the recursive verifier and
the numerical depth checker. Both use the very same board and section
condition at a leaf, with the resulting output as the feedback word. -/
set_option autoImplicit false
namespace Replay.Host.Relay.Full
open Uniform

theorem tail_of_fight {U : Spec ℕ} (e : Exact U) {G V k : ℕ} {s : Record ℕ}
    {p a w S m : ℕ} {zs : List ℕ} (hd : m + zs.length = U.D)
    (h : Relay.fight (Format.mk (B := standardBinary) U.N U.cap U.D) G V k s p a w m
      (Format.turnAt zs.length) zs S) :
    Full.tail standardBinary U G V k s p a w zs.length (code standardBinary U.N zs) S :=
  Play.encode e p a w (Full.finish standardBinary U G V k s p a w)
    (Relay.fight (Format.mk (B := standardBinary) U.N U.cap U.D) G V k s p a w)
    (fun _ _ hz hf v u ho => hf v u (format_of_output e hz ho))
    (fun _ _ _ _ hx => hx) hd h

/-- An exact set of prefix tables suffices to encode every standard
feedback round, including all challenges resumed from saved prefixes. -/
theorem of_valid {U : Spec ℕ} (e : Exact U) {G K V : ℕ}
    (hv : Relay.valid (Format.mk (B := standardBinary) U.N U.cap U.D) G K V) :
    Full.valid standardBinary U G K V := by
  refine ⟨e.laws,hv.1,?_⟩
  intro k t b S r hm
  obtain ⟨older,resume⟩ := hv.2 k t b S r hm
  refine ⟨fun p a w ht => Full.tail_of_fight e (m := U.D) (zs := []) rfl (older p a w ht),?_⟩
  intro p a w i Z hi hr hs
  obtain ⟨zs,rfl,rfl⟩ := e.read i Z hr
  apply Full.tail_of_fight e (Nat.sub_add_cancel hi.le)
  apply resume p a w zs hi
  unfold Format.saved
  rw [Natural.standard_num]
  exact hs

variable {X : Type} [LinearOrder X] {R : Probe X} {B : Binary R} {U : Spec X}

theorem fight_of_tail {G V k : X} {s : Record X} {p a w S : X} {d m : ℕ} {zs : List X}
    (h : R.Laws) (hc : closed B U) (hd : U.D = Format.num R d) (hl : m + zs.length = d)
    (ht : Full.tail B U G V k s p a w (Format.num R zs.length) (code B U.N zs) S) :
    Relay.fight (Format.mk (B := B) U.N U.cap d) G V k s p a w m (Format.turnAt zs.length) zs S :=
  Play.decode h hc hd p a w (Full.finish B U G V k s p a w)
    (Relay.fight (Format.mk (B := B) U.N U.cap d) G V k s p a w)
    (fun _ _ hz hf v u ho => hf v u (output_of_format h hc hd hz ho))
    (fun _ _ _ _ hx => hx) hl ht

/-- At standard depth, forward closure suffices in an arbitrary host.
The board, horizon, budget, ledgers and prefix tables can all be nonstandard. -/
theorem to_valid {G K V : X} {d : ℕ} (h : R.Laws) (hd : U.D = Format.num R d)
    (hv : Full.valid B U G K V) :
    Relay.valid (Format.mk (B := B) U.N U.cap d) G K V := by
  refine ⟨hv.2.1,?_⟩
  intro k t b S r hm
  obtain ⟨older,resume⟩ := hv.2.2 k t b S r hm
  refine ⟨fun p a w ht => Full.fight_of_tail h hv.1 hd (zs := []) rfl (older p a w ht),?_⟩
  intro p a w zs hz hs
  change zs.length < d at hz
  exact Full.fight_of_tail h hv.1 hd (Nat.sub_add_cancel hz.le)
    (resume p a w _ _ (by rw [hd]; exact num_lt h hz) (closure h hv.1 hd zs hz.le).1 hs)

end Replay.Host.Relay.Full
