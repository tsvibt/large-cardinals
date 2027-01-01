module

public import Cardinals.Triples.SyntaxGates

/-!
# The physical layout of each macro

P and N are 11 and 12 for a positive constructor, reversed for
the De Morgan dual. A block index is the full formula code.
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

structure Common (b p c n : V) : Prop where
  ctx : At p (addr b c n 0) (leafRow (height b) (frame b n) (hold b n))
  posK : At p (addr b c n 13) (deny (rankAt b c) (frame b n) (addr b c n 11))
  negK : At p (addr b c n 14) (deny (rankAt b c) (frame b n) (addr b c n 12))

structure LeafBlock (b p c n x y : V) : Prop where
  pos : At p (addr b c n 11) (leafRow (rankAt b c) (frame b n) x)
  neg : At p (addr b c n 12) (leafRow (rankAt b c) (frame b n) y)

structure ConjBlock (b p c n u v P N : V) : Prop where
  posL : At p (addr b c n 1) (liftRow (allow b c) (frame b n) (addr b u n P))
  negL : At p (addr b c n 2) (liftRow (allow b c) (frame b n) (addr b u n N))
  posR : At p (addr b c n 3) (liftRow (allow b c) (frame b n) (addr b v n P))
  negR : At p (addr b c n 4) (liftRow (allow b c) (frame b n) (addr b v n N))
  posPair : At p (addr b c n 5) (meetRow (allow b c) (frame b n) (addr b c n 1) (addr b c n 3))
  posK : At p (addr b c n 6) (deny (allow b c) (frame b n) (addr b c n 5))
  leftK : At p (addr b c n 7) (deny (allow b c) (frame b n) (addr b c n 2))
  rightK : At p (addr b c n 8) (deny (allow b c) (frame b n) (addr b c n 4))
  negPair : At p (addr b c n 9) (meetRow (allow b c+1) (frame b n) (addr b c n 7) (addr b c n 8))
  pos : At p (addr b c n P) (deny (allow b c+1) (frame b n) (addr b c n 6))
  neg : At p (addr b c n N) (deny (allow b c+1) (frame b n) (addr b c n 9))

structure BindBlock (b p c n u P N : V) : Prop where
  posArg : At p (addr b c n 1) (liftRow (allow b c) (frame b (n+1)) (addr b u (n+1) P))
  negArg : At p (addr b c n 2) (liftRow (allow b c) (frame b (n+1)) (addr b u (n+1) N))
  guard : At p (addr b c n 3) (leafRow (allow b c) (frame b (n+1)) (guardAt b n c))
  later : At p (addr b c n 4) (liftRow (allow b c+1) (frame b (n+1)) (addr b c n 3))
  posPair : At p (addr b c n 5) (meetRow (allow b c) (frame b (n+1)) (addr b c n 3) (addr b c n 1))
  posSome : At p (addr b c n 6) (projectRow (allow b c) (frame b n) (addr b c n 5) (extra b n))
  posK : At p (addr b c n 7) (deny (allow b c) (frame b n) (addr b c n 6))
  negK : At p (addr b c n 8) (deny (allow b c) (frame b (n+1)) (addr b c n 2))
  negPair : At p (addr b c n 9) (meetRow (allow b c+1) (frame b (n+1)) (addr b c n 4) (addr b c n 8))
  negSome : At p (addr b c n 10) (projectRow (allow b c+1) (frame b n) (addr b c n 9) (extra b n))
  pos : At p (addr b c n P) (deny (allow b c+1) (frame b n) (addr b c n 7))
  neg : At p (addr b c n N) (deny (allow b c+1) (frame b n) (addr b c n 10))

theorem lt0 : (0 : V) < 1 := _root_.zero_lt_one
theorem lt1 : (1 : V) < 2 := Ground.one_lt_two
theorem lt2 : (2 : V) < 3 := by
  rw [show (3 : V) = 2+1 by norm_num]
  exact lt_add_one _
theorem lt3 : (3 : V) < 4 := by
  rw [show (4 : V) = 3+1 by norm_num]
  exact lt_add_one _
theorem lt4 : (4 : V) < 5 := by
  rw [show (5 : V) = 4+1 by norm_num]
  exact lt_add_one _
theorem lt5 : (5 : V) < 6 := by
  rw [show (6 : V) = 5+1 by norm_num]
  exact lt_add_one _
theorem lt6 : (6 : V) < 7 := by
  rw [show (7 : V) = 6+1 by norm_num]
  exact lt_add_one _
theorem lt7 : (7 : V) < 8 := by
  rw [show (8 : V) = 7+1 by norm_num]
  exact lt_add_one _
theorem lt8 : (8 : V) < 9 := by
  rw [show (9 : V) = 8+1 by norm_num]
  exact lt_add_one _
theorem lt9 : (9 : V) < 10 := by
  rw [show (10 : V) = 9+1 by norm_num]
  exact lt_add_one _
theorem lt10 : (10 : V) < 11 := by
  rw [show (11 : V) = 10+1 by norm_num]
  exact lt_add_one _
theorem lt11 : (11 : V) < 12 := by
  rw [show (12 : V) = 11+1 by norm_num]
  exact lt_add_one _
theorem lt12 : (12 : V) < 13 := by
  rw [show (13 : V) = 12+1 by norm_num]
  exact lt_add_one _
theorem lt13 : (13 : V) < 14 := by
  rw [show (14 : V) = 13+1 by norm_num]
  exact lt_add_one _
theorem lt14 : (14 : V) < 15 := by
  rw [show (15 : V) = 14+1 by norm_num]
  exact lt_add_one _
theorem lt15 : (15 : V) < 16 := by
  rw [show (16 : V) = 15+1 by norm_num]
  exact lt_add_one _

theorem fit14 : (14 : V) < 16 := lt14.trans lt15

theorem fit13 : (13 : V) < 16 := lt13.trans fit14

theorem fit12 : (12 : V) < 16 := lt12.trans fit13

theorem fit11 : (11 : V) < 16 := lt11.trans fit12

theorem fit10 : (10 : V) < 16 := lt10.trans fit11

theorem fit9 : (9 : V) < 16 := lt9.trans fit10

theorem fit8 : (8 : V) < 16 := lt8.trans fit9

theorem fit7 : (7 : V) < 16 := lt7.trans fit8

theorem fit6 : (6 : V) < 16 := lt6.trans fit7

theorem fit5 : (5 : V) < 16 := lt5.trans fit6

theorem fit4 : (4 : V) < 16 := lt4.trans fit5

theorem fit3 : (3 : V) < 16 := lt3.trans fit4

theorem fit2 : (2 : V) < 16 := lt2.trans fit3

theorem fit1 : (1 : V) < 16 := lt1.trans fit2

theorem fit0 : (0 : V) < 16 := lt0.trans fit1

variable {b p z n u v : V}

theorem Rows.get (rows : Rows b p) (hz : z+1 ≤ limit b) (hn : n ≤ limit b)
    {k : V} (hk : k < 16) :
    At p (addr b (z+1) n k) (instruction b z n k) :=
  rows.atRow ((lt_add_one z).le.trans hz) hn hk

theorem Rows.common (rows : Rows b p) (hz : z+1 ≤ limit b) (hn : n ≤ limit b) :
    Common b p (z+1) n := by
  constructor
  · have h := rows.get hz hn fit0
    norm_num [instruction,mux] at h
    exact h
  · have h := rows.get hz hn fit13
    norm_num [instruction,here,mux] at h
    exact h
  have h := rows.get hz hn fit14
  norm_num [instruction,here,mux] at h
  exact h

end Cardinals.Triples.Code.Internal.MatrixPA.Syntax
end
