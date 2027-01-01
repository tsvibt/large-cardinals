module

public import Cardinals.Triples.OneColumnMoves

/-!
# The one-column principle supplies paired configurations

A chain consumes one move per edge. Two more moves make the two
copies and separate the distinguished base. Each extra edge at the
front increases the numerical support by one. The resource index k
is a move count, independent of the height h.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.OneColumn
open Code Code.Internal IsMapping Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {g e s S n B k h l r : V}

def Prepared (t : Valid false g e s) (S B h l r : V) : Prop :=
  ∃ D X x U W, Chain t h r S D ∧ Edge t h D X ∧ Pair t h l X x U W ∧
    t.table.le (point t W h) (point t B (l+1+1+1+r))

theorem prepared_arith (t : Valid false g e s) (S B h l : V) :
    ℒₒᵣ-predicate (Prepared t S B h l) := by
  have d : ℒₒᵣ-predicate[V] (fun r => ∃ D X x U W, Chain t h r S D ∧ Edge t h D X ∧
      Pair t h l X x U W ∧ cmp false g e (coord t W h) (coord t B (l+1+1+1+r))) := by
    iterate 5 apply Definable.exs
    apply Definable.and
    · apply DefinableRel₄.comp (P := Chain t) <;> infer_instance
    apply Definable.and
    · apply DefinableRel₃.comp (P := Edge t) <;> infer_instance
    apply Definable.and
    · apply DefinableRel₄.comp (P := Pair t h l) <;> infer_instance
    apply DefinableRel₄.comp (P := cmp false)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord t) <;> infer_instance
    apply DefinableFunction₂.comp (F := coord t)
    · infer_instance
    apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
  exact d.of_iff fun _ => by simp only [Prepared,coord,t.rep.le]

namespace certificate
variable (d : certificate g e s S n B) (hn : h ≤ n)
include hn

/-- Image of the entire old chain, preceded by the edge on S. -/
theorem chain : ∀ k ≤ n, ∃ W, Chain d.1 h k S W ∧
    d.1.table.le (point d.1 W h) (point d.1 B k) := by
  have ar : ℒₒᵣ-predicate[V] (fun k => k ≤ n → ∃ W, Chain d.1 h k S W ∧
      cmp false g e (coord d.1 W h) (coord d.1 B k)) := by
    apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·)) <;> infer_instance
    apply Definable.exs
    apply Definable.and
    · apply DefinableRel₄.comp (P := Chain d.1) <;> infer_instance
    apply DefinableRel₄.comp (P := cmp false)
    · infer_instance
    · infer_instance
    · apply DefinableFunction₂.comp (F := coord d.1) <;> infer_instance
    apply DefinableFunction₂.comp (F := coord d.1) <;> infer_instance
  refine Descent.induction ?_ (fun _ => ⟨S,.nil (d.column.truncate hn),d.first hn⟩) ?_
  · exact ar.of_iff fun _ => by simp only [coord,d.1.rep.le]
  intro k ih enough
  have lt := lt_iff_succ_le.mpr enough
  obtain ⟨W,old,cap⟩ := ih lt.le
  obtain ⟨x,U,_,f,b,lim⟩ := d.allocate hn lt
  have bound := d.1.table.le_trans (d.1.table.extensive _ _) (lim _ cap)
  obtain ⟨u,w,eq⟩ := single d.1 x
  rw [← eq] at bound
  obtain ⟨X,Z,next,start,last⟩ := old.image w (d.1.table.tie_ne_of_le bound (d.visible enough))
  rw [← last h le_rfl] at bound
  exact ⟨Z,.cons (b.same_image f (Shift.of_image w eq start)) next,bound⟩

/-- Pair formation uses the second image, then one further image
creates the edge from the original column to the new anchor. -/
theorem initial (enough : l+1+1+1 ≤ n) : Prepared d.1 S B h l 0 := by
  have prev := lt_iff_succ_le.mpr enough
  have start := lt_iff_succ_le.mpr prev.le
  obtain ⟨W,old,cap⟩ := d.chain hn _ start.le
  obtain ⟨x,O,tie,f,b,lim⟩ := d.allocate hn start
  have upper := lim _ cap
  obtain ⟨U,Z,pair,twice⟩ := Pair.create old tie f b
    (d.1.table.tie_ne_of_le upper (d.visible prev.le))
  rw [← twice h le_rfl] at upper
  obtain ⟨y,A,_,a,edge,top⟩ := d.allocate hn prev
  have bound := d.1.table.le_trans (d.1.table.extensive _ _) (top _ upper)
  obtain ⟨u,w,eq⟩ := single d.1 y
  rw [← eq] at bound
  obtain ⟨X,U',W',p,z,_,last⟩ := pair.image w (d.1.table.tie_ne_of_le bound (d.visible enough))
  rw [← last h le_rfl] at bound
  exact ⟨S,X,_,U',W',.nil edge.source,edge.same_image a (Shift.of_image w eq z),
    p,by rwa [add_zero]⟩

theorem prepare (l : V) :
    ∀ r, l+1+1+1+r ≤ n → Prepared d.1 S B h l r := by
  refine Descent.induction ?_ (fun h => d.initial hn (by rwa [add_zero] at h)) ?_
  · apply Definable.imp
    · apply DefinableRel.comp (P := (· ≤ ·))
      · apply DefinableFunction₂.comp (F := (· + ·)) <;> infer_instance
      infer_instance
    exact prepared_arith d.1 S B h l
  intro r ih enough
  rw [← add_assoc] at enough
  have lt := lt_iff_succ_le.mpr enough
  obtain ⟨D,X,x,U,W,c,b,pair,top⟩ := ih lt.le
  let p : Labels s := ⟨x,pair.1⟩
  obtain ⟨y,A,_,f,edge,lim⟩ := d.allocate hn lt
  have bound := d.1.table.le_trans (d.1.table.extensive _ _) (lim _ top)
  obtain ⟨u,w,eq⟩ := single d.1 y
  rw [← eq] at bound
  obtain ⟨X',U',W',new,z,_,last⟩ :=
    Pair.image (p := p) pair w (d.1.table.tie_ne_of_le bound (d.visible enough))
  have vis : act d.1 w (point d.1 X h) ≠ d.1.table.e := by
    obtain ⟨_,_,_,_,_,_,first,_⟩ := new
    rw [← z h le_rfl]
    exact first.source.visible
  have mid := d.1.table.ne_of_lt ((act_end d.1 w).strict (b.sep le_rfl le_rfl) vis)
  obtain ⟨S',D',tail,start,endD⟩ := c.image w mid
  have first := edge.same_image f (Shift.of_image w eq start)
  rw [← last h le_rfl] at bound
  exact ⟨D',X',_,U',W',.cons first tail,b.image w endD z vis,new,by rwa [← add_assoc]⟩

theorem paired_supported (enough : l+3+r ≤ n) :
    ∃ X x U W, Available d.1 h h S X ∧ Pair d.1 h l X x U W ∧
      Present d.1 h S (coord d.1 U 0) r := by
  have eq : l+1+1+1 = l+3 := by
    rw [add_assoc l 1 1,add_assoc l,show (1:V)+1+1 = 3 by norm_num]
  obtain ⟨D,X,x,U,W,c,b,pair,_⟩ := d.prepare hn l r (by rwa [eq])
  have base := c.before b
  refine ⟨X,x,U,W,⟨le_rfl,base.gap,base⟩,pair,?_⟩
  obtain ⟨_,_,O,_,_,_,first,into,_⟩ := pair
  have future := (b.trans first).trans into
  exact (present_iff d.1 h S r (point d.1 U 0)).mpr
    ⟨D,c.truncate tsub_le_self,future.sep tsub_le_self zero_le⟩

end certificate

/-- The old F budget also suffices, so the trial decoder can use
the same room predicate on the number of requested levels. -/
theorem paired_supported {m : V} (d : certificate g e s S m B)
    (size : h+1+(l+3+n)*(2*h+4) ≤ m) :
    ∃ X x U W, Available d.1 h h S X ∧ Pair d.1 h l X x U W ∧
      Present d.1 h S (coord d.1 U 0) n := by
  have one : (1 : V) ≤ 4 := by norm_num
  have many := mul_le_mul_of_nonneg_left (one.trans (le_add_self : (4:V) ≤ 2*h+4))
    (show (0 : V) ≤ l+3+n from zero_le)
  rw [mul_one] at many
  exact d.paired_supported ((le_self_add.trans le_self_add).trans size)
    ((many.trans le_add_self).trans size)

/-- The same supported pair conclusion used by the lower-bound
argument. All height, future and support requests are internal. -/
theorem seed_in_model (hc : V↓[ℒₒᵣ] ⊧ C) (h l r : V) :
    ∃ g e s S : V, ∃ t : Valid false g e s, ∃ X x U W,
      Available t h h S X ∧ Pair t h l X x U W ∧ Present t h S (coord t U 0) r := by
  let m := max h (l+3+r)
  have pos : 0 < m := by
    have three : (0 : V) < 3 := by norm_num
    exact ((three.trans_le le_add_self).trans_le le_self_add).trans_le (le_max_right _ _)
  obtain ⟨_,bad | ⟨g,_,e,_,s,_,S,_,B,_,d⟩⟩ := (OneColumn.sentence_iff.mp hc) m
  · exact (pos.ne' bad).elim
  exact ⟨g,e,s,S,d.1,d.paired_supported (le_max_left _ _) (le_max_right _ _)⟩

end Cardinals.Triples.OneColumn
end
