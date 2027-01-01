module
public import Replay.EncodeBits

@[expose] public section

/-! Numerical checks for registration with a variable number of whole-word
moves. Three tables certify prefix operations. Each challenge also carries
a finite set of nodes closed under the required moves of the tail game. -/
set_option autoImplicit false
namespace Replay.Host.Uniform

structure Spec (X : Type) where
  N : X
  cap : X
  D : X
  L : X
  J : X
  H : X

variable {X : Type} [LinearOrder X] {R : Probe X} (B : Binary R) (U : Spec X)

def code (N : X) (zs : List X) : X := R.pack (zs.map (fun z => B.key z N))

def rep (_B : Binary R) (U : Spec X) (i Z : X) : Prop :=
  R.digit U.L (R.pack [i,Z]) = true

def add (i Z w Z' : X) : Prop :=
  R.digit U.J (R.pack [i,Z,B.key w U.N,Z']) = true

def view (_B : Binary R) (U : Spec X) (i Z j Z' : X) : Prop :=
  R.digit U.H (R.pack [i,Z,j,Z']) = true

def closed : Prop :=
  rep B U R.ops.base R.ops.base ∧
  (∀ w, add B U R.ops.base R.ops.base w (R.pair (B.key w U.N) R.ops.base)) ∧
  (∀ j, j < U.N → view B U R.ops.base R.ops.base j R.ops.base) ∧
  ∀ i Z x, i < U.D →
    (rep B U i Z → rep B U (R.ops.next i) (R.pair (B.key x U.N) Z)) ∧
    (∀ w Z', add B U i Z w Z' →
      add B U (R.ops.next i) (R.pair (B.key x U.N) Z) w (R.pair (B.key x U.N) Z')) ∧
    ∀ j Z', view B U i Z j Z' →
      view B U (R.ops.next i) (R.pair (B.key x U.N) Z) j (R.pair (B.key x (R.ops.next j)) Z')

structure Exact (U : Spec ℕ) : Prop where
  laws : closed standardBinary U
  read : ∀ i Z, rep standardBinary U i Z →
    ∃ zs : List ℕ, i = zs.length ∧ Z = code standardBinary U.N zs
  append : ∀ (zs : List ℕ) w Z',
    add standardBinary U zs.length (code standardBinary U.N zs) w Z' →
    Z' = code standardBinary U.N (zs ++ [w])
  look : ∀ (zs : List ℕ) j Z', j < U.N →
    view standardBinary U zs.length (code standardBinary U.N zs) j Z' →
    Z' = code standardBinary (j+1) zs

def saved (S p a w i Z : X) : Prop :=
  R.digit S (R.pair i (R.pair (B.key p U.cap) (R.pair (B.key a U.cap)
    (R.pair (B.key w U.N) Z)))) = true

def output (p a w Z v u : X) : Prop :=
  let b := R.digit a R.ops.base
  (∀ j, j < U.N → R.digit v j = B.move b a w j) ∧
    ∀ j, j < U.N → ∃ Y, view B U U.D Z j Y ∧ R.digit u j = R.digit p
      (R.pair j (R.pair (B.key (if b then v else w) (R.ops.next j))
        (R.pair (B.key (if b then w else v) (R.ops.next j)) Y)))

def finish (V k : X) (s : Record X) (P A p a w Z S : X) : Prop :=
  let F := Format.mk (B := B) U.N U.cap 0
  ∀ v u, output B U p a w Z v u →
    ∃ t b r, F.inspect s t ∧ Format.old R s.book b ∧ F.ticket b P A ∧
      Format.old R s.rows r ∧ F.row r a u ∧ F.marked V k ⟨t,b,S,r⟩

def node (R : Probe X) (C i Z S : X) : Prop :=
  R.digit C (R.pack [i,Z,S]) = true

def check (V k : X) (s : Record X) (P A p a w C i Z S : X) : Prop :=
  (i = U.D → finish B U V k s P A p a w Z S) ∧
  (i < U.D → ∃ T, Format.old R S T ∧ saved B U T p a w i Z ∧
    ((R.digit a R.ops.base ≠ R.digit i R.ops.base →
      ∃ x, ∀ Z', add B U i Z x Z' → node R C (R.ops.next i) Z' T) ∧
     (R.digit a R.ops.base = R.digit i R.ops.base →
      ∀ x Z', add B U i Z x Z' → node R C (R.ops.next i) Z' T)))

def tail (V k : X) (s : Record X) (P A p a w i Z S : X) : Prop :=
  ∃ C, node R C i Z S ∧ ∀ l Y T, node R C l Y T → check B U V k s P A p a w C l Y T

def step (V k : X) (s : Record X) : Prop :=
  let F := Format.mk (B := B) U.N U.cap 0
  ∀ P, ∃ A,
    (∀ w, tail B U V k s P A P A w R.ops.base R.ops.base s.saves) ∧
    (∀ p a w, F.ticket s.book p a → tail B U V k s P A p a w R.ops.base R.ops.base s.saves) ∧
    ∀ p a w i Z, i < U.D → rep B U i Z → saved B U s.saves p a w i Z →
      tail B U V k s P A p a w i Z s.saves

def valid (K V : X) : Prop :=
  let F := Format.mk (B := B) U.N U.cap 0
  closed B U ∧ F.marked V K ⟨K,R.ops.base,R.ops.base,R.ops.base⟩ ∧
    ∀ k t b S r, F.marked V (R.ops.next k) ⟨t,b,S,r⟩ → step B U V k ⟨t,b,S,r⟩

end Replay.Host.Uniform
