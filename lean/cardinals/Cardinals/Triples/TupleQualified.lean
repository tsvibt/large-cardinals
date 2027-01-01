module

public import Cardinals.Triples.TupleEligible
public import Cardinals.Triples.TupleTrial

/-!
# The qualified domain on one enumeration

The domain may depend on the trial height. All three coordinates
of the signed reading use the same qualification as a new binder.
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

variable (k B H : V) (hb : (point t B H).val = base w) (d : LabelsPA.Filter V)
    (h : V) {S m x a i j l : V}

def domainAt := Row.labels t B H hb (policy t k B H hb d h)

def guard : RankTest (domainAt t k B H hb d h) (k+1) :=
  ((Ground.low t hb H B (policy t k B H hb d h)).raise
    (show 1 ≤ k+1 by rw [add_comm]; exact le_self_add)).both (eligibility t k B H hb d h)

theorem guard_iff : (guard t k B H hb d h).holds S a ↔ full t k B H hb d S a :=
  Iff.rfl

theorem automatic (ha : (domainAt t k B H hb d h).valid (point t S 0) a)
    (lo : π₁ a = base w) : (guard t k B H hb d h).holds S a := by
  have p : Ground.CodeAt t H B (policy t k B H hb d h) (point t S 0) (LabelsPA.fieldAt a 5) a :=
    ⟨ha,lo,rfl⟩
  exact ⟨Ground.qualified t hb H B _ p,.inl lo⟩

theorem triples (le : k+1 ≤ h) (high : 1+1 < h)
    (hi : i < m) (hj : j < m) (hl : l < m) :
    Safe ((allTest (guard t k B H hb d h) m).raise le)
      ((triple (domainAt t k B H hb d h) m i j l hi hj hl).signs
        (Row.reads t B H hb (policy t k B H hb d h))) (0+1) :=
  Row.on_screened t B H hb (shaped t k d) h (full t k B H hb d)
    (full_def t k B H hb d) (guard t k B H hb d h) le high
    (fun _ _ => (guard_iff t k B H hb d h).mp) hi hj hl

theorem compile_cells (N : V) (start : Column t H B) (small : k+1 ≤ 1+1+1+1+1+1) :
    ∃ bound, ∀ h : V, bound < h → ∀ (le : k+1 ≤ h)
      (F G : Signs ((domainAt t k B H hb d h).prod (domainAt t k B H hb d h)) (1+1)),
      Safe (twoQualified (guard t k B H hb d h) le) F (0+1) →
      Safe (twoQualified (guard t k B H hb d h) le) G (0+1) →
      Compiled (guard t k B H hb d h) le F G N := by
  obtain ⟨bound,go⟩ := compile_domains (t := t) (B := B) (H := H) N small
  exact ⟨bound,fun h hi le F G =>
    go h hi (domainAt t k B H hb d h) le (guard t k B H hb d h) F G start hb
      (bounded_labels (Ground.pool t H B (policy t k B H hb d h)) t hb)⟩

end Cell

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples
end