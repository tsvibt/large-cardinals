module

public import Cardinals.Triples.SyntaxResult
public import Cardinals.Triples.SyntaxAllowances

/-!
# Truth, falsity and the two signs of an atomic relation

Truth uses the whole bounded address set. The positive and negative
relation constructors query identical primitive tables in opposite
order. Their supplied tests need only the rank and cost of a reading.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA.Syntax
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 2200000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Signs
variable {p b n c z u v i j k r x a d e B H h : V}
    {t : Valid false (graph (world p)) (unit (world p)) (carrier (world p))}
    {L K : Slots t (point t B H)}

variable {Z : Scope t B H (height b)}

def fixedTest (L : Slots t (point t B H)) (r x : V) : RankTest L r where
  holds _ _ := x = 0
  defined := by apply DefinableRel.comp (P := Eq) <;> infer_instance
  image _ _ _ _ _ yes := yes
  grow _ _ _ _ yes := yes

def constants (L : Slots t (point t B H)) (r : V) : Signs L r :=
  ⟨fixedTest L r 0,fixedTest L r 1⟩

theorem constants_safe {D : RankTest L h} (rh : r < h) (m : V) :
    Safe D (constants L r) m := by
  apply Safe.weaken (mk := (show 0 ≤ m from zero_le))
  apply Signs.literal rh
  intro _ _ _ _ _
  change ((1 : V) = 0 ↔ ¬ (0 : V) = 0)
  simp

theorem full_data (fr : Frame L (frame b n)) (hp : world p = trial b) (z : V) :
    Data (fixedTest L (rankAt b (z+1)) 0) (allBits b z n (trial b)) := by
  intro S a clean _ ha
  rw [← hp]
  have bound := pair_le_pair (clean_le clean) (lt_of_mem_rng ((fr.valid _ _).mpr ha)).le
  exact ⟨fun _ => rfl,fun _ => mem_under_iff.mpr (lt_succ_iff_le.mpr bound)⟩

theorem empty_data (L : Slots t (point t B H)) (r : V) :
    Data (fixedTest L r 1) 0 := by
  intro S a _ _ _
  change (⟪S,a⟫ ∈ (0 : V) ↔ (1 : V) = 0)
  exact iff_of_false (fun h => (show 0 ≤ ⟪S,a⟫ from zero_le).not_gt (lt_of_mem h)) _root_.one_ne_zero

theorem LeafBlock.result {x y : V} (rows : LeafBlock b p c n x y)
    (fr : Frame Z.dom (frame b n)) {F : Signs Z.dom (rankAt b c)}
    (px : Data F.pos x) (ny : Data F.neg y) (safe : Safe Z.ctx F (charge (allow b c))) :
    Result b c n Z :=
  ⟨F,⟨rows.pos.load fr px,rows.neg.load fr ny⟩,safe⟩

def Atom (b c n v : V) (Z : Scope t B H (height b)) :=
  ∃ F : Signs Z.dom (1+1), Safe Z.ctx F (0+1) ∧
    ∀ le : 1+1 ≤ rankAt b c,
      Data (F.pos.raise le) (atomAt b n v 0) ∧ Data (F.neg.raise le) (atomAt b n v 1)

theorem two_le (b c : V) : 1+1 ≤ rankAt b c := by
  have h : 1 ≤ allow b c + 1 := by rw [add_comm]; exact le_self_add
  exact add_le_add_left h 1

theorem Atom.pad (atom : Atom b c n v Z) (base : Column t H B)
    (high : rankAt b c < height b) :
    ∃ F : Signs Z.dom (rankAt b c), Safe Z.ctx F (charge (allow b c)) ∧
      Data F.pos (atomAt b n v 0) ∧ Data F.neg (atomAt b n v 1) := by
  obtain ⟨F,safe,tables⟩ := atom
  have small := (two_le b c).trans (charge_bounds (allow b c)).1
  have cost : 0+1+(0+1) ≤ charge (allow b c) := by simpa only [zero_add] using small
  exact ⟨F.raise (two_le b c),(safe.pad base (two_le b c) high).weaken cost,tables (two_le b c)⟩

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
