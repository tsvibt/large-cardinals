module
public import Replay.RelayCore
public import Replay.Uniform

@[expose] public section

/-! Variable-depth feedback. The numerical representation of whole-word
moves is the same as in registration. The board is fixed and the initial
section is read at the zero word. -/
set_option autoImplicit false
namespace Replay.Host.Relay.Full
open Uniform
variable {X : Type} [LinearOrder X] {R : Probe X} (B : Binary R) (U : Spec X)

def finish (G V k : X) (s : Record X) (p a w Z S : X) : Prop :=
  let F := Format.mk (B := B) U.N U.cap 0
  ∀ v u, Uniform.output B U p a w Z v u →
    ∃ P A t b r, sectionCode B U.N G u P ∧ F.inspect s t ∧ Format.old R s.book b ∧
      F.ticket b P A ∧ Format.old R s.rows r ∧ F.row r a u ∧ F.marked V k ⟨t,b,S,r⟩

def check (G V k : X) (s : Record X) (p a w C i Z S : X) : Prop :=
  (i = U.D → finish B U G V k s p a w Z S) ∧
  (i < U.D → ∃ T, Format.old R S T ∧ saved B U T p a w i Z ∧
    ((R.digit a R.ops.base ≠ R.digit i R.ops.base →
      ∃ x, ∀ Z', add B U i Z x Z' → node R C (R.ops.next i) Z' T) ∧
     (R.digit a R.ops.base = R.digit i R.ops.base →
      ∀ x Z', add B U i Z x Z' → node R C (R.ops.next i) Z' T)))

def tail (G V k : X) (s : Record X) (p a w i Z S : X) : Prop :=
  ∃ C, node R C i Z S ∧ ∀ l Y T, node R C l Y T → check B U G V k s p a w C l Y T

def step (G V k : X) (s : Record X) : Prop :=
  let F := Format.mk (B := B) U.N U.cap 0
  (∀ p a w, F.ticket s.book p a → tail B U G V k s p a w R.ops.base R.ops.base s.saves) ∧
  ∀ p a w i Z, i < U.D → rep B U i Z → saved B U s.saves p a w i Z →
    tail B U G V k s p a w i Z s.saves

def valid (G K V : X) : Prop :=
  let F := Format.mk (B := B) U.N U.cap 0
  closed B U ∧
  (∃ P A b, sectionCode B U.N G R.ops.base P ∧ F.ticket b P A ∧
    F.marked V K ⟨K,b,R.ops.base,R.ops.base⟩) ∧
  ∀ k t b S r, F.marked V (R.ops.next k) ⟨t,b,S,r⟩ → step B U G V k ⟨t,b,S,r⟩

def win (D K N : X) : Prop :=
  ∀ G, ∃ cap L J H V, valid B ⟨N,cap,D,L,J,H⟩ G K V

end Replay.Host.Relay.Full
