module

public import Cardinals.Triples.GuardPair

/-!
# Positive cells in a paired trial

In a code ⟪P,A⟫ only P₀ and A₀,…,A₅ are used. The boundary P₀ is
strictly between the base and A₀. The whole cell precedes the current
column. Eligibility uses a coded word at positions 5 and 6, without
requiring a full edge from A.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
open Language Code Code.Internal GroundCode

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def earlier (w S i U j : M) :=
  ¬cmp false (graph w) (unit w) (entry w U j) (entry w S i)

def valid (w c : M) :=
  earlier w (base w) (π₁ w) (π₁ c) 0 ∧
    earlier w (π₁ c) 0 (π₂ c) 0 ∧ column w 5 (π₂ c) ∧
    earlier w (π₂ c) 5 (current w) 0

def eligible (w c : M) :=
  5 < π₁ w ∧ position w (π₂ c) (current w) 5 (5+1)

def placement (w c : M) := valid w c ∧ eligible w c

def below (w c d : M) := earlier w (π₂ c) 5 (π₁ d) 0

theorem earlier_def : ℒₒᵣ-relation₅[M] earlier := by
  unfold earlier
  apply Definable.not
  apply DefinableRel₄.comp (P := cmp false)
  · apply DefinableFunction₁.comp (F := graph); infer_instance
  · apply DefinableFunction₁.comp (F := unit); infer_instance
  · apply DefinableFunction₃.comp (F := entry) <;> infer_instance
  apply DefinableFunction₃.comp (F := entry) <;> infer_instance

theorem valid_def : ℒₒᵣ-relation[M] valid := by
  have := earlier_def (M := M)
  unfold valid
  apply Definable.and
  · apply DefinableRel₅.comp (P := earlier)
    · infer_instance
    · apply DefinableFunction₁.comp (F := base); infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₅.comp (P := earlier)
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₁); infer_instance
    · infer_instance
    · apply DefinableFunction₁.comp (F := pi₂); infer_instance
    infer_instance
  apply Definable.and
  · apply DefinableRel₃.comp (P := column)
    · infer_instance
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₂); infer_instance
  apply DefinableRel₅.comp (P := earlier)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := current); infer_instance
  infer_instance

theorem eligible_def : ℒₒᵣ-relation[M] eligible := by
  unfold eligible
  apply Definable.and
  · apply DefinableRel.comp (P := (· < ·))
    · infer_instance
    apply DefinableFunction₁.comp (F := pi₁); infer_instance
  apply DefinableRel₅.comp (P := position)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · apply DefinableFunction₁.comp (F := current); infer_instance
  · infer_instance
  infer_instance

theorem placement_def : ℒₒᵣ-relation[M] placement := by
  have := valid_def (M := M)
  have := eligible_def (M := M)
  unfold placement
  apply Definable.and
  · apply DefinableRel.comp (P := valid) <;> infer_instance
  apply DefinableRel.comp (P := eligible) <;> infer_instance

theorem below_def : ℒₒᵣ-relation₃[M] below := by
  have := earlier_def (M := M)
  unfold below
  apply DefinableRel₅.comp (P := earlier)
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₂); infer_instance
  · infer_instance
  · apply DefinableFunction₁.comp (F := pi₁); infer_instance
  infer_instance

variable {w v z g e s H L B U V y A n h l c d f : M}

theorem earlier_iff (t : Valid false (graph w) (unit w) (carrier w)) (S i X j : M) :
    earlier w S i X j ↔ t.table.lt (point t S i) (point t X j) := by
  rw [earlier,entry_eq t,entry_eq t]
  exact not_congr (t.rep.le _ _)

def precedes (t : Valid false g e s) (S i X j : M) :=
  t.table.lt (point t S i) (point t X j)

private theorem readEarlier (t : Valid false (graph w) (unit w) (carrier w)) (S i X j : M) :
    earlier w S i X j ↔ precedes t S i X j := earlier_iff t S i X j

theorem valid_iff (t : Valid false g e s) :
    valid (Guard.pack H L g e s B U y A) c ↔
      t.table.lt (point t B H) (point t (π₁ c) 0) ∧
      t.table.lt (point t (π₁ c) 0) (point t (π₂ c) 0) ∧ Column t 5 (π₂ c) ∧
      t.table.lt (point t (π₂ c) 5) (point t U 0) := by
  let w := Guard.pack H L g e s B U y A
  have t' : Valid false (graph w) (unit w) (carrier w) := by
    simpa only [w,Guard.pack,GroundCode.graph,GroundCode.unit,carrier,tail,pi₁_pair,pi₂_pair] using t
  change valid w c ↔ _
  simp only [valid,readEarlier t',column_iff t']
  simp only [w,Guard.pack,GroundCode.graph,GroundCode.unit,carrier,base,current,tail,pi₁_pair,pi₂_pair]
  rfl

theorem eligible_iff (t : Valid false g e s) :
    eligible (Guard.pack H L g e s B U y A) c ↔ 5 < H ∧ Position t (π₂ c) U 5 (5+1) := by
  let w := Guard.pack H L g e s B U y A
  have t' : Valid false (graph w) (unit w) (carrier w) := by
    simpa only [w,Guard.pack,GroundCode.graph,GroundCode.unit,carrier,tail,pi₁_pair,pi₂_pair] using t
  change eligible w c ↔ _
  simp only [eligible,position_iff t']
  simp only [w,Guard.pack,GroundCode.graph,GroundCode.unit,carrier,current,tail,pi₁_pair,pi₂_pair]

theorem below_iff (t : Valid false g e s) :
    below (Guard.pack H L g e s B U y A) c d ↔
      t.table.lt (point t (π₂ c) 5) (point t (π₁ d) 0) := by
  let w := Guard.pack H L g e s B U y A
  have t' : Valid false (graph w) (unit w) (carrier w) := by
    simpa only [w,Guard.pack,GroundCode.graph,GroundCode.unit,carrier,tail,pi₁_pair,pi₂_pair] using t
  change below w c d ↔ _
  simp only [below,readEarlier t']
  simp only [w,Guard.pack,GroundCode.graph,GroundCode.unit,carrier,tail,pi₁_pair,pi₂_pair]
  rfl

private theorem entry_core (w S i : M) : entry (core w) S i = entry w S i := by
  have hs : carrier (core w) = carrier w := by
    simp only [carrier,core,setTail,tail,pi₁_pair,pi₂_pair]
  have hu : GroundCode.unit (core w) = GroundCode.unit w := by
    simp only [GroundCode.unit,core,setTail,tail,pi₁_pair,pi₂_pair]
  by_cases h : IsMapping.zget S i ∈ carrier w <;> simp [entry,hs,hu,h]

theorem valid_core (w c : M) : valid (core w) c ↔ valid w c := by
  simp only [valid,earlier,column,entry_core]
  simp only [GroundCode.graph,GroundCode.unit,base,current,core,setTail,tail,pi₁_pair,pi₂_pair]

theorem eligible_core (w c : M) : eligible (core w) c ↔ eligible w c := by
  simp only [eligible,position,entry_core]
  simp only [GroundCode.graph,GroundCode.unit,carrier,current,core,setTail,tail,pi₁_pair,pi₂_pair]

theorem below_core (w c d : M) : below (core w) c d ↔ below w c d := by
  simp only [below,earlier,entry_core]
  simp only [GroundCode.graph,GroundCode.unit,core,setTail,tail,pi₁_pair,pi₂_pair]

theorem placement_core (w c : M) : placement (core w) c ↔ placement w c :=
  and_congr (valid_core w c) (eligible_core w c)

theorem trans (hr : Ground.Room n h l w) (mid : valid w d)
    (cd : below w c d) (df : below w d f) : below w c f := by
  have t := GroundCode.valid hr
  rw [← valid_core,valid,earlier_iff t,earlier_iff t,column_iff t] at mid
  rw [← below_core,below,earlier_iff t] at cd df ⊢
  exact t.table.lt_trans cd (t.table.lt_trans mid.2.1
    (t.table.lt_of_le_of_lt (mid.2.2.1.mono zero_le le_rfl) df))

theorem irrefl (hr : Ground.Room n h l w) (ok : valid w c) : ¬below w c c := by
  have t := GroundCode.valid hr
  rw [← valid_core,valid,earlier_iff t,earlier_iff t,column_iff t] at ok
  rw [← below_core,below,earlier_iff t]
  exact fun bad => bad (t.table.le_trans (t.table.le_of_lt ok.2.1)
    (ok.2.2.1.mono zero_le le_rfl))

/-- Use the position-6 witness on the edge to transport the old
eligibility witness. Its six inputs are all fixed up to a tie. -/
theorem pass {t : Valid false g e s} {X : M} (height : 5 < H)
    (col : Column t 5 X) (gap : t.table.lt (point t X 5) (point t U 0))
    (pos : Position t X U 5 (5+1)) (step : Edge t H U V) :
    Position t X V 5 (5+1) := by
  obtain ⟨i,p,wp,fp,eq,cap⟩ := pos
  have high := lt_iff_succ_le.mp height
  obtain ⟨_,_,w,fw,move,last⟩ := step.at_pos (lt_add_one 5) high
  obtain ⟨z,r,fr,comm⟩ := transport t w wp fp
  refine ⟨i,z,r,fr.mono (extensive t w _),?_,?_⟩
  · intro k hk
    have fix := fw _ (t.table.lt_of_le_of_lt (col.mono hk le_rfl) gap)
    apply t.table.tie_trans ((act_end t r).tie (t.table.tie_symm fix))
    rw [comm]
    exact t.table.tie_trans ((act_end t w).tie (eq k hk)) (move k hk)
  apply t.table.le_trans ((act_end t r).le (move 5 le_rfl).2)
  rw [comm]
  exact t.table.le_trans ((act_end t w).le (t.table.le_trans cap
    (t.table.le_of_lt (step.sep high height.le)))) last

theorem valid_advance (step : Guard.Advance w v) (ok : valid w c) : valid v c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,t,edge,_⟩ := step
  obtain ⟨p,gap,col,top⟩ := (valid_iff t).mp ok
  exact (valid_iff t).mpr ⟨p,gap,col,t.table.lt_trans top (edge.sep zero_le zero_le)⟩

theorem placement_advance (step : Guard.Advance w v) (ok : placement w c) : placement v c := by
  refine ⟨valid_advance step ok.1,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,t,edge,_⟩ := step
  obtain ⟨_,_,col,top⟩ := (valid_iff t).mp ok.1
  obtain ⟨height,pos⟩ := (eligible_iff t).mp ok.2
  exact (eligible_iff t).mpr ⟨height,pass height col top pos edge⟩

theorem below_advance (step : Guard.Advance w v) (c d : M) : below v c d ↔ below w c d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,t,_⟩ := step
  rw [below_iff t,below_iff t]

/-- Take the old time as the new boundary and the intervening
column as the cell. Every valid old cell is strictly below it. -/
theorem upper (hr : Ground.Room n (5+1) l w) (p : Guard.paired (core w))
    (first : Guard.Advance w v) (second : Guard.Advance v z) :
    placement z ⟪current w,current v⟫ ∧
      ∀ c, valid w c → below z c ⟪current w,current v⟫ := by
  have live := Guard.paired_zero hr p
  have ht : 5+1 ≤ π₁ w := by
    obtain ⟨_,_,_,_,_,_,_,high,_,_,rfl⟩ := hr
    rwa [pi₁_pair]
  constructor
  · obtain ⟨H,L,g,e,s,B,U,V,y,A,rfl,rfl,t,step,_⟩ := first
    obtain ⟨_,_,_,_,_,_,_,W,_,_,same,rfl,_,next,_⟩ := second
    simp only [Guard.pack,pair_ext_iff] at same
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl⟩ := same
    have start := ((Guard.live_iff t).mp live).2.1
    simp only [Guard.pack,pi₁_pair] at ht
    have high := lt_iff_succ_le.mpr ht
    rw [placement,valid_iff t,eligible_iff t]
    simp only [current,Guard.pack,tail,pi₁_pair,pi₂_pair]
    exact ⟨⟨start.start,step.sep zero_le zero_le,step.target.truncate high.le,
      next.sep high.le zero_le⟩,high,next.at_pos (lt_add_one 5) ht⟩
  intro c ok
  rw [below_advance second,below_advance first,below,pi₁_pair]
  exact ok.2.2.2

end Cardinals.Triples.Selection.Bounded.Store.PhysicalCell
end
