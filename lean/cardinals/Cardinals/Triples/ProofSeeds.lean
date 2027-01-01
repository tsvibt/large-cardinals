module

public import Cardinals.Triples.ProofDescent
public import Cardinals.Triples.InternalSeeds

/-!
# One F request for all the numerals in a proof

We may choose the agreement cost a, base height b and an extra allowance k
after seeing the proof D. In a single pair we obtain support for every index
through D, including the conclusion's input and every block count. This only
gives initial support. Lengths assigned later by a limit move are unrestricted.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Cardinals.Triples.Reflection
open Code Code.Internal

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def request (D a b k : M) : M :=
  let h := b + D
  h + 1 + (a + 4 + 3 + (D + k)) * (2 * h + 4)

structure ProofSeed (D a b k : M) where
  g : M
  e : M
  s : M
  B : M
  data : Data false g e s B (request D a b k)
  S : M
  z : M
  U : M
  W : M
  available : Available data.1 (b+D) (b+D) B S
  pair : Pair data.1 (b+D) (a+4) S z U W
  supports : Present data.1 (b+D) B (coord data.1 U 0) (D+k)

namespace ProofSeed
variable {D a b k : M} (P : ProofSeed D a b k)

theorem of_data {g e s B : M} (d : Data false g e s B (request D a b k)) :
    Nonempty (ProofSeed D a b k) := by
  obtain ⟨S,z,U,W,av,p,sup⟩ :=
    paired_supported (h := b+D) (l := a+4) (n := D+k) d le_rfl
  exact ⟨⟨g,e,s,B,d,S,z,U,W,av,p,sup⟩⟩

theorem in_model (f : M↓[ℒₒᵣ] ⊧ F) (D a b k : M) : Nonempty (ProofSeed D a b k) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,d⟩ := (Code.sentence_iff false).mp f (request D a b k)
  exact of_data d

def supported (n : M) := Present P.data.1 (b+D) P.B (coord P.data.1 P.U 0) n

theorem through {n : M} (hn : n ≤ D) : P.supported n :=
  Present.down (y := point P.data.1 P.U 0) P.supports (hn.trans le_self_add)

theorem on_line {j n : M} (hj : j ≤ D) (d : Derivation Iteration.theory j)
    (φ : SetTheorySemisentence 1) (h : application φ n ∈ fstIdx j) : P.supported n :=
  P.through ((index_lt _ _).trans (Evaluation.member_lt ⟨rfl,d⟩ hj h)).le

theorem conclusion {x : M} (hd : Proof Iteration.theory D (application assertion x)) :
    P.supported x :=
  P.on_line le_rfl hd.2 assertion (by rw [hd.1]; simp)

theorem block {j i : M} (hj : j ≤ D) (d : Derivation Iteration.theory j)
    (h : application blockFormula (i+1) ∈ fstIdx j) :
    b + (i+1) ≤ b + D ∧ P.supported (i+1) := by
  have lt := (index_lt _ _).trans (Evaluation.member_lt ⟨rfl,d⟩ hj h)
  exact ⟨add_le_add_right lt.le _, P.through lt.le⟩

end ProofSeed

/-- The remaining construction can start at an already supported pair.
There is no further obligation to obtain such a pair uniformly from F. -/
def ReadsSeeds : Prop :=
  ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x D : V),
    (ℒₒᵣ).IsSentence x → IsPrenexHierarchy 𝚺 1 x →
    Proof Iteration.theory D (application assertion x) →
    ∃ a b k : V, ProofSeed D a b k → Nonempty (Comparison x D)

theorem builds_of_seeds (h : ReadsSeeds) : BuildsComparisons := by
  intro V _ _ x D hc hp hd
  obtain ⟨a,b,k,read⟩ := h V x D hc hp hd
  refine ⟨request D a b k, fun _ _ _ _ d => ?_⟩
  obtain ⟨P⟩ := ProofSeed.of_data d
  exact read P

theorem lower_of_seeds (h : ReadsSeeds) : 𝗣𝗔 ⊢ F 🡒 rfn :=
  lower_of_comparisons (builds_of_seeds h)

end Cardinals.Triples.Reflection
end
