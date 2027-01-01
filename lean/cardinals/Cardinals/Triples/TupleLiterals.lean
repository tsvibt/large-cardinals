module

public import Cardinals.Triples.TuplePrimitives

/-!
# The compiler reads exactly the intended binary relations

The statement concerns ordinary columns at the specified rank.
No chain length or retained context is needed to decode the bits.
Negated atoms use the identical two inputs in reverse order.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {w B H h n m r S U a u v x y z i j k D N d : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {L K : Slots t (point t B H)}
open Signs
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped Cardinals.Triples.Reflection
open Syntax
variable {E : RankTest L r} {le : r ≤ h} {T b c R : V}
    {F G : Signs (L.prod L) (1+1)}


def Sees (F G : Signs (L.prod L) (1+1)) (D b c n R v i j : V) :=
  ∀ S a, Column t (rankAt b c) S → Accepts L (width D n) (point t S 0) a →
    (bitAt b 11 ⟪c,n,S,a⟫ ↔ dispatch F G R i S (argsAt n v a)) ∧
    (bitAt b 12 ⟪c,n,S,a⟫ ↔ dispatch F G R j S (argsAt n v a))

def LiteralLaw (F G : Signs (L.prod L) (1+1)) (D b : V) :=
  ∀ n k R v, (ℒₛₑₜ).IsRel k R → IsSemitermVec ℒₛₑₜ k n v →
    (Fit b (qqRel k R v) n → Sees F G D b (qqRel k R v) n R v 0 1) ∧
    (Fit b (qqNRel k R v) n → Sees F G D b (qqNRel k R v) n R v 1 0)

theorem atom_table
    (packed : Packed b N h (share (fields E (answers F G) D h T d)))
    (depth : n ≤ N) (payload : u ≤ N) (sj : j ≤ 1) :
    atomAt b n u j =
      tabulate (answers F G) (carrier w) h ⟪n,u,j⟫ (frameAt T D n) := by
  rw [packed.atom depth payload sj]
  have eq : ∀ z : V, share (fields E (answers F G) D h T d) ⟪4,z⟫ =
      fields E (answers F G) D h T d ⟪4,z⟫ := by
    intro z
    unfold share
    rw [pi₁_pair]
    norm_num [mux]
  rw [eq,field_atom]

theorem decode_table
    (packed : Packed b N h (share (fields E (answers F G) D h T d)))
    (hn : n ≤ N) (hu : u ≤ N) (hi : i ≤ 1) (fr : Frame (domain L (width D n)) (frameAt T D n))
    (A : RankTest (domain L (width D n)) (1+1))
    (read : ∀ S a, answers F G ⟪n,u,i⟫ S a ↔ A.holds S a) (fit : Fit b c n) :
    Syntax.Data (A.raise (two_le b c)) (atomAt b n u i) := by
  rw [atom_table packed hn hu hi]
  have high := (packed.2.2.1.high fit.code).le.trans packed.2.1.le
  exact uniform (h := h) (answers_def F G) A fr read _ high (two_le b c)

theorem literals (size : Enough D N)
    (f : Safe (twoQualified E le) F (0+1)) (g : Safe (twoQualified E le) G (0+1))
    (fr : ∀ n ≤ N, Frame (domain L (width D n)) (frameAt T D n))
    (packed : Packed b N h (share (fields E (answers F G) D h T d)))
    (hw : world (compile b) = w) : LiteralLaw F G D b := by
  subst w
  intro n k R v hr hv
  have leaf : ∀ c, Fit b c n → ⟪k,R,v⟫ ≤ c →
      ∃ Y : Signs (domain L (width D n)) (1+1),
        Frame (domain L (width D n)) (frame b n) ∧
        Syntax.Data (Y.pos.raise (two_le b c)) (atomAt b n ⟪k,R,v⟫ 0) ∧
        Syntax.Data (Y.neg.raise (two_le b c)) (atomAt b n ⟪k,R,v⟫ 1) ∧
        (∀ S a, dispatch F G R 0 S (argsAt n v a) ↔ Y.pos.holds S a) ∧
        (∀ S a, dispatch F G R 1 S (argsAt n v a) ↔ Y.neg.holds S a) := by
    intro c fit small
    have hn := fit.depth.trans packed.1.le
    have hu := (small.trans fit.code).trans packed.1.le
    obtain ⟨Y,_,y,z⟩ := decode_atom size f g hr hv hu
    refine ⟨Y,?_,decode_table packed hn hu zero_le (fr n hn) Y.pos y fit,
      decode_table packed hn hu le_rfl (fr n hn) Y.neg z fit,?_,?_⟩
    · unfold frame
      rw [packed.field zero_le hn]
      have eq : share (fields E (answers F G) D h T d) ⟪0,n⟫ =
          fields E (answers F G) D h T d ⟪0,n⟫ := by
        unfold share
        rw [pi₁_pair]
        norm_num [mux]
      rw [eq,field_domain]
      exact fr n hn
    · simpa only [answers,pi₁_pair,pi₂_pair] using y
    simpa only [answers,pi₁_pair,pi₂_pair] using z
  constructor
  · intro fit S a col ha
    have out := (compiled b).rel (z := ⟪0,k,R,v⟫) fit.code fit.depth (by rw [pi₁_pair])
    rw [pi₂_pair] at out
    obtain ⟨Y,fx,px,nx,y,z⟩ := leaf _ fit ((le_pair_right 0 _).trans (lt_add_one _).le)
    simp only [bitAt,pi₁_pair,pi₂_pair]
    exact ⟨((out.pos.load fx px).2.2.2 col ha).trans (y S a).symm,
      ((out.neg.load fx nx).2.2.2 col ha).trans (z S a).symm⟩
  intro fit S a col ha
  have out := (compiled b).nrel (z := ⟪1,k,R,v⟫) fit.code fit.depth (by rw [pi₁_pair])
  rw [pi₂_pair] at out
  obtain ⟨Y,fx,px,nx,y,z⟩ := leaf _ fit ((le_pair_right 1 _).trans (lt_add_one _).le)
  simp only [bitAt,pi₁_pair,pi₂_pair]
  exact ⟨((out.pos.load fx nx).2.2.2 col ha).trans (z S a).symm,
    ((out.neg.load fx px).2.2.2 col ha).trans (y S a).symm⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end
