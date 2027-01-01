module

public import Cardinals.Triples.LabelExample

/-!
# Qualification and readings of actual numbers

The rank-one test is the rejection of the first bit together with
the second bit. On bottom labels the rejection is witnessed by the
absence of the first bit at every image.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


namespace Ground

variable {w x a u v n S : V} (t : Valid false (graph w) (unit w) (carrier w))
    {b : Labels (carrier w)} (hb : b.val = base w) (H B : V) (d : Filter V)

theorem one_lt_two : (1 : V) < 2 := by
  rw [show (2 : V) = 1+1 by norm_num]
  exact lt_add_one _

def low : RankTest ((pool t H B d).system t hb) 1 :=
  ((((policy t H B d).restricted.ordered.signed.bit t hb
    (_root_.zero_lt_one.trans one_lt_two)).K).raise (r := 1) (by simp)).both
    (((policy t H B d).restricted.ordered.signed.bit t hb one_lt_two).raise zero_le)

theorem qualified (h : CodeAt t H B d (point t S 0) n a) :
    (low t hb H B d).holds S a := by
  refine ⟨?_,(decode (extract t H B d h).2.1).2.1⟩
  rintro ⟨f,U,_,col,send,bit⟩
  have next := push_number t hb H B d f h (send 0 zero_le).1 col.start
  exact (decode (extract t H B d next).2.1).1 bit

theorem above (hu : (pool t H B d).valid w x u) :
    leq w (base w) (π₁ u) := by
  by_cases e : π₁ u = base w
  · have mem := (((pool t H B d).valid_iff _ _ _).mp hu).2.1
    rw [← e]
    exact (t.2.1 _ mem).2.2
  have test : (policy t H B d).test w ((pool t H B d).prior w x u) x u :=
    ((pool t H B d).fields t hu).2.2.2.2.2
  exact (test.2 e).1

theorem answers (h : CodeAt t H B d x n a) (hu : (pool t H B d).valid w x u)
    (r s i : V) : Answer w a i ⟪r,s,u,v⟫ ↔ i = 3 := by
  have p := extract t H B d h
  have mem : base w ∈ carrier w := by
    rw [← h.2.1]
    exact (((pool t H B d).valid_iff _ _ _).mp h.1).2.1
  have time := (((pool t H B d).valid_iff _ _ _).mp h.1).1
  have eq := boundary_of (payload mem (present_bound t p.1 time)) p.2.1
  have out : Outside w a ⟪u,v⟫ := by
    left
    rw [eq,pi₁_pair]
    exact above t H B d hu
  simp [Answer,out]

end Ground

end Cardinals.Triples.Code.Internal.LabelsPA
end
