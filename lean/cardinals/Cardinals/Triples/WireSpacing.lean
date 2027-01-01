module

public import Cardinals.Triples.WireCode

/-!
# Decoding the two consecutive positions for a pair
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinals.Triples.Reflection

namespace Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
open Language IsMapping LabelsPA Records OnePair ArithmeticRecord SavedRecord Signs
open Cardinals.Triples.Selection Cardinals.Triples.Selection.Bounded.Store
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Syntax

set_option maxHeartbeats 3000000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {o w p b c n u v i j k r x a d e B H h D N T S U W X Y Z m l q z f y s I : V}

namespace Wire

theorem block_step (n : V) : block (n+1) = block n+1+1+1 := by
  unfold block
  ac_rfl

theorem space (h : i < j) : block i+1+1 < block j := by
  have le := lt_iff_succ_le.mp h
  refine lt_iff_succ_le.mpr ?_
  rw [← block_step]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le le) le)
    le_rfl) le_rfl) le_rfl

theorem separate (h : i < j) : block i+1 < block j :=
  (lt_add_one _).trans (space h)

theorem increasing (h : i < j) : block i < block j :=
  (lt_add_one _).trans (separate h)

theorem block_inj (e : block i = block j) : i = j :=
  le_antisymm (le_of_not_gt fun h => (increasing h).ne e.symm)
    (le_of_not_gt fun h => (increasing h).ne e)

theorem no_adjacent (i j : V) : block i+1 ≠ block j := by
  rcases lt_or_ge i j with h|h
  · exact (separate h).ne
  have l : block j ≤ block i := h.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun k => (increasing k).le)
  exact (l.trans_lt (lt_add_one _)).ne'

theorem no_two (i j : V) : block i+1+1 ≠ block j := by
  rcases lt_or_ge i j with h|h
  · exact (space h).ne
  have l : block j ≤ block i := h.eq_or_lt.elim (fun e => e ▸ le_rfl) (fun k => (increasing k).le)
  exact ((l.trans_lt (lt_add_one _)).trans (lt_add_one _)).ne'

theorem decode_eq {r s : V} (e : code x y = code r s) : x = r ∧ y = s := by
  have eq : ⟪x,y⟫ = ⟪r,s⟫ := block_inj e
  exact ⟨by simpa using congrArg pi₁ eq,by simpa using congrArg pi₂ eq⟩

theorem small_left (x y : V) : x+1 < code x y := by
  have h : x ≤ ⟪x,y⟫+⟪x,y⟫+⟪x,y⟫ := (le_pair_left _ _).trans le_add_self
  exact (add_le_add h le_rfl).trans_lt ((lt_add_one _).trans (lt_add_one _))

theorem small_right (x y : V) : y+1 < code x y+1 := by
  have h : y ≤ ⟪x,y⟫+⟪x,y⟫+⟪x,y⟫ := (le_pair_right _ _).trans le_add_self
  exact (add_le_add h le_rfl).trans_lt (((lt_add_one _).trans (lt_add_one _)).trans (lt_add_one _))

theorem code_pos (x y : V) : 0 < code x y := zero_le.trans_lt (small_left _ _)

def reads (x y z : V) := (rel (x+1) z ∧ x+1 < z) ∧ (rel (y+1) (z+1) ∧ y+1 < z+1)

theorem read_iff (x y z : V) : reads x y z ↔ z = code x y := by
  rw [reads,forward,forward]
  constructor
  · rintro ⟨⟨_,h⟩,_,k⟩
    rcases h with ⟨a,b,e,rfl⟩ | ⟨a,b,_,rfl⟩ | ⟨bad,_⟩
    · have ea : x = a := add_right_cancel e
      rcases k with ⟨u,v,_,f⟩ | ⟨u,v,ey,f⟩ | ⟨bad,_⟩
      · exact (no_adjacent _ _ f).elim
      · have eq := decode_eq (add_right_cancel f)
        rw [ea,show y = v from add_right_cancel ey,eq.2]
      exact ((zero_le.trans_lt (lt_add_one _)).ne' bad).elim
    · rcases k with ⟨u,v,_,f⟩ | ⟨u,v,_,f⟩ | ⟨bad,_⟩
      · exact (no_two _ _ f).elim
      · exact (no_adjacent _ _ (add_right_cancel f)).elim
      exact ((zero_le.trans_lt (lt_add_one _)).ne' bad).elim
    exact ((zero_le.trans_lt (lt_add_one _)).ne' bad).elim
  rintro rfl
  exact ⟨⟨small_left _ _,.inl ⟨x,y,rfl,rfl⟩⟩,small_right _ _,.inr (.inl ⟨x,y,rfl,rfl⟩)⟩

theorem fetch (y u v : V) :
    rel 0 (code (code y u) v) ↔ Profile.Bottom.query y u v := by
  have pos := code_pos (code y u) v
  have e := forward 0 (code (code y u) v)
  rw [and_iff_left pos,and_iff_right pos] at e
  rw [e]
  constructor
  · rintro (⟨x,z,bad,_⟩|⟨x,z,bad,_⟩|⟨_,a,b,c,e,t⟩)
    · exact ((zero_le.trans_lt (lt_add_one _)).ne bad).elim
    · exact ((zero_le.trans_lt (lt_add_one _)).ne bad).elim
    obtain ⟨eq,rfl⟩ := decode_eq e
    obtain ⟨rfl,rfl⟩ := decode_eq eq
    exact t
  exact fun h => .inr (.inr ⟨rfl,y,u,v,rfl,h⟩)

end Wire

end Cardinals.Triples.Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw
end
