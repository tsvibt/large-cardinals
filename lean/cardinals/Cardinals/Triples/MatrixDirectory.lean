module

public import Cardinals.Triples.MatrixSafety

/-!
# Adding a sign record to a shared directory

Keep all old instruction addresses. In addition to the context and
two signs, make both all-image rejections available to a consumer.
The prefix of directory records is also unchanged.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.MatrixPA
open Language IsMapping LabelsPA
open Cardinals.Triples.Selection

set_option maxHeartbeats 1500000

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Signs
variable {p q d e i j w B H h : V}
    {t : Valid false (graph w) (unit w) (carrier w)}
    {u : Entry t B H h}


theorem snoc (d n z : V) :
    ∃ e, (∀ i < n, zget e i = zget d i) ∧ zget e n = z := by
  obtain ⟨Y,hy⟩ := constant_array z 1
  obtain ⟨e,old,last⟩ := append_letters d n Y 1
  have eq := (last 0 _root_.zero_lt_one).trans (hy 0 _root_.zero_lt_one)
  rw [add_zero] at eq
  exact ⟨e,old,eq⟩

theorem six (a b c x y z : V) :
    ∃ d, zget d 0 = a ∧ zget d 1 = b ∧ zget d 2 = c ∧
      zget d 3 = x ∧ zget d 4 = y ∧ zget d 5 = z := by
  obtain ⟨d0,_,h0⟩ := snoc 0 0 a
  obtain ⟨d1,p1,h1⟩ := snoc d0 1 b
  obtain ⟨d2,p2,h2⟩ := snoc d1 2 c
  obtain ⟨d3,p3,h3⟩ := snoc d2 3 x
  obtain ⟨d4,p4,h4⟩ := snoc d3 4 y
  obtain ⟨d5,p5,h5⟩ := snoc d4 5 z
  have l0 : (0 : V) < 1 := _root_.zero_lt_one
  have l1 : (1 : V) < 2 := Ground.one_lt_two
  have l2 : (2 : V) < 3 := by rw [show (3 : V) = 2+1 by norm_num]; exact lt_add_one _
  have l3 : (3 : V) < 4 := by rw [show (4 : V) = 3+1 by norm_num]; exact lt_add_one _
  have l4 : (4 : V) < 5 := by rw [show (5 : V) = 4+1 by norm_num]; exact lt_add_one _
  have lt4 := l3.trans l4
  have lt3 := l2.trans l3
  have lt2 := l1.trans l2
  have lt1 := l0.trans l1
  refine ⟨d5,?_,?_,?_,?_,?_,h5⟩
  · rw [p5 0 (lt1.trans (l2.trans lt4)),p4 0 (lt1.trans lt3),p3 0 (lt1.trans l2),
      p2 0 lt1,p1 0 l0,h0]
  · rw [p5 1 (lt2.trans lt4),p4 1 (lt2.trans l3),p3 1 lt2,p2 1 l1,h1]
  · rw [p5 2 (l2.trans lt4),p4 2 lt3,p3 2 l2,h2]
  · rw [p5 3 lt4,p4 3 l3,h3]
  rw [p5 4 l4,h4]


theorem Packet.keep (s : Packet p d i u) (pq : Extends p q)
    (same : zget e i = zget d i) : Packet q e i u := by
  have eq (k : V) : fieldAt e i k = fieldAt d i k := by rw [fieldAt,fieldAt,same]
  exact ⟨(eq _).trans s.cost,s.rank,by rw [eq]; exact s.context.keep pq,
    by rw [eq]; exact s.pos.keep pq,by rw [eq]; exact s.neg.keep pq,
    by rw [eq]; exact s.kpos.keep pq,by rw [eq]; exact s.kneg.keep pq⟩

theorem record (u : Entry t B H h) (ctx : Produce p u.context) (answers : Produces p u.answer)
    (high : u.rank < h) (d j : V) :
    ∃ q e, Added p q ∧ (∀ i < j, zget e i = zget d i) ∧ Packet q e j u := by
  obtain ⟨q0,a,p0,sa⟩ := ctx.output
  obtain ⟨q1,b,p1,sb⟩ := answers.1.run q0 p0.toExtends
  obtain ⟨q2,c,p2,sc⟩ := answers.2.run q1 (p0.trans p1).toExtends
  have p02 := (p0.trans p1).trans p2
  obtain ⟨q3,x,p3,sx⟩ := answers.1.reject.run q2 p02.toExtends
  obtain ⟨q4,y,p4,sy⟩ := answers.2.reject.run q3 (p02.trans p3).toExtends
  obtain ⟨r,h0,h1,h2,h3,h4,h5⟩ := six u.cost a b c x y
  obtain ⟨e,old,last⟩ := snoc d j r
  have tail := p3.trans p4
  refine ⟨q4,e,(p02.trans p3).trans p4,old,?_,high,?_,?_,?_,?_,?_⟩
  · rw [fieldAt,last,h0]
  · rw [fieldAt,last,h1]; exact sa.keep (p1.trans (p2.trans tail)).toExtends
  · rw [fieldAt,last,h2]; exact sb.keep (p2.trans tail).toExtends
  · rw [fieldAt,last,h3]; exact sc.keep tail.toExtends
  · rw [fieldAt,last,h4]; exact sx.keep p4.toExtends
  rw [fieldAt,last,h5]
  exact sy

end Cardinals.Triples.Code.Internal.MatrixPA
end
