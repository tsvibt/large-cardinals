module

public import Cardinals.Triples.TupleSubstitute

/-!
# The two signs of the predecessor relation

At a positive parent this is R(y,0,x). At a numerical parent
membership requires a numerical child with strictly smaller value.
This is the relation before passage to bisimulation.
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
namespace Cell
open Signs
variable {w : V} (t : Valid false (graph w) (unit w) (carrier w))
    (k B H : V) (hb : (point t B H).val = base w) (d : LabelsPA.Filter V) (h : V)
    {x y : Labels (carrier w)} {S U a z : V}

theorem deny_at_zero (ha : (pairs t k B H hb d h).valid (point t S 0) a)
    (pos : π₁ (π₂ a) ≠ base w) (hz : zeroCode t k B H hb d h S z)
    {A : RankTest (triplesAt t k B H hb d h) (1+1)}
    {N : V → Prop} {dn : ℒₒᵣ-predicate N} {stable : StableAt t k B H hb d h N}
    (no : (substitute t k B H hb d h A N dn stable).K.holds S a) :
    A.K.holds S (atZero a z) := by
  rintro ⟨f,U,b,col,send,hit⟩
  have xy := (send 0 zero_le).1
  apply no
  refine ⟨f,U,b,col,send,?_⟩
  change evaluates t k B H hb d h A N U
    ((pairs t k B H hb d h).push f (point t S 0) (point t U 0) a)
  refine .inr ⟨?_,(domainAt t k B H hb d h).push f (point t S 0) (point t U 0) z,
    Ground.push_number t hb H B (policy t k B H hb d h) f hz xy col.start,?_⟩
  · rw [pairs,push_any,pi₂_pair]
    exact mt (is_base t k B H hb d h ha.2 f xy col.start).mp pos
  rw [atZero_push]
  exact hit

theorem lt_def (w : V) : ℒₒᵣ-predicate (smaller w) := by
  apply DefinableRel.comp (P := smaller) <;> infer_instance

theorem lt_stable : StableAt t k B H hb d h (smaller w) :=
  fun _ _ _ ha f xy vy lo => smaller_push t k B H hb d h ha f xy vy lo

def predecessor : Signs (pairs t k B H hb d h) (1+1) :=
  ⟨substitute t k B H hb d h (Row.reads t B H hb (policy t k B H hb d h)).pos
      (smaller w) (lt_def w) (lt_stable t k B H hb d h),
   substitute t k B H hb d h (Row.reads t B H hb (policy t k B H hb d h)).neg
      (fun a => ¬smaller w a) (Definable.not (lt_def w))
        (fun x y a ha f xy vy lo => not_congr (lt_stable t k B H hb d h x y a ha f xy vy lo))⟩

theorem numerical (lo : π₁ (π₂ a) = base w) :
    ((predecessor t k B H hb d h).pos.holds S a ↔ smaller w a) ∧
    ((predecessor t k B H hb d h).neg.holds S a ↔ ¬smaller w a) := by
  simp [predecessor,substitute,evaluates,lo]

theorem reads_at (pos : π₁ (π₂ a) ≠ base w) (hz : zeroCode t k B H hb d h S z) :
    ((predecessor t k B H hb d h).pos.holds S a ↔
      (Row.reads t B H hb (policy t k B H hb d h)).pos.holds S (atZero a z)) ∧
    ((predecessor t k B H hb d h).neg.holds S a ↔
      (Row.reads t B H hb (policy t k B H hb d h)).neg.holds S (atZero a z)) := by
  have law (A : RankTest (triplesAt t k B H hb d h) (1+1)) (N : V → Prop) :
      evaluates t k B H hb d h A N S a ↔ A.holds S (atZero a z) := by
    constructor
    · rintro (⟨lo,_⟩ | ⟨_,q,hq,hit⟩)
      · exact (pos lo).elim
      have eq : q = z := Ground.unique t hb H B (policy t k B H hb d h) hq hz
      rwa [eq] at hit
    exact fun hit => .inr ⟨pos,z,hz,hit⟩
  let R := Row.reads t B H hb (policy t k B H hb d h)
  exact ⟨law R.pos (smaller w),law R.neg (fun a => ¬smaller w a)⟩

theorem predecessor_safe (start : Column t H B) (le : k+1 ≤ h) (high : 1+1 < h) :
    Safe (twoQualified (guard t k B H hb d h) le) (predecessor t k B H hb d h) (0+1) := by
  let D := policy t k B H hb d h
  have ok := Row.safe t B H hb D (guard t k B H hb d h) le high
    (Row.enforced t B H hb (shaped t k d) h (full t k B H hb d) (full_def t k B H hb d)
      (guard t k B H hb d h) le high (fun _ _ => (guard_iff t k B H hb d h).mp))
  have context (S a z : V) (ha : (pairs t k B H hb d h).valid (point t S 0) a)
      (held : (twoQualified (guard t k B H hb d h) le).holds S a)
      (hz : zeroCode t k B H hb d h S z) :
      (triplesAt t k B H hb d h).valid (point t S 0) (atZero a z) ∧
      (threeQualified (guard t k B H hb d h) le).holds S (atZero a z) := by
    simp only [triplesAt,pairs,Slots.prod_valid,threeQualified,RankTest.both,RankTest.raise,
      RankTest.left,fresh,twoQualified,atZero,pi₁_pair,pi₂_pair]
    exact ⟨⟨ha.2,hz.1,ha.1⟩,held.2,automatic t k B H hb d h hz.1 hz.2.1,held.1⟩
  constructor
  · intro S U a av path ha held hit
    by_cases lo : π₁ (π₂ a) = base w
    · have law := numerical t k B H hb d h (S := S) lo
      exact (law.2.mp hit.2) (law.1.mp hit.1)
    obtain ⟨z,hz,_⟩ := zero_at t k B H hb d h start av
    obtain ⟨valid,good⟩ := context S a z ha held hz
    have law := reads_at t k B H hb d h lo hz
    exact ok.direct av path valid good ⟨law.1.mp hit.1,law.2.mp hit.2⟩
  intro S U a av path ha held miss
  by_cases lo : π₁ (π₂ a) = base w
  · have col := path.source.truncate (lt_iff_succ_le.mp high)
    by_cases small : smaller w a
    · exact (predecessor t k B H hb d h).pos.conflict col ha miss.1 (.inl ⟨lo,small⟩)
    exact (predecessor t k B H hb d h).neg.conflict col ha miss.2 (.inl ⟨lo,small⟩)
  obtain ⟨z,hz,_⟩ := zero_at t k B H hb d h start av
  obtain ⟨valid,good⟩ := context S a z ha held hz
  exact ok.dual av path valid good
    ⟨deny_at_zero t k B H hb d h ha lo hz (N := smaller w) (dn := lt_def w)
       (stable := lt_stable t k B H hb d h) miss.1,
     deny_at_zero t k B H hb d h ha lo hz (N := fun a => ¬smaller w a)
       (dn := Definable.not (lt_def w))
       (stable := fun x y a valid f xy vy p => not_congr (lt_stable t k B H hb d h x y a valid f xy vy p))
       miss.2⟩

theorem compile_predecessor (N : V) (start : Column t H B) (small : k+1 ≤ 1+1+1+1+1+1) :
    ∃ bound, ∀ h : V, bound < h → ∀ (le : k+1 ≤ h), 1+1 < h →
      ∀ F : Signs (pairs t k B H hb d h) (1+1),
      Safe (twoQualified (guard t k B H hb d h) le) F (0+1) →
      Compiled (guard t k B H hb d h) le F (predecessor t k B H hb d h) N := by
  obtain ⟨bound,go⟩ := compile_cells t k B H hb d N start small
  exact ⟨bound,fun h hi le high F ok =>
    go h hi le F _ ok (predecessor_safe t k B H hb d h start le high)⟩

end Cell

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end