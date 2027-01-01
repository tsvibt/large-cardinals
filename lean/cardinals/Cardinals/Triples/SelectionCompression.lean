module

public import Cardinals.Triples.SelectionRequests
public import Cardinals.Triples.InternalCommandsCompression

/-!
# The two simultaneous reserves in the command decision

Use l+1 edges for the failure argument, leaving j edges for the command.
Both the initial and advanced trials have the same distinguished pair of
past columns. Compression may replace that pair by its simultaneous image.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

namespace Cardinals.Triples.Selection
open Language

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Code Code.Internal

/-- A particular interpretation of the retained tests A and a new matrix P.
The table, height, ranks and slots can all vary from trial to trial. -/
structure Layout (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  g : M
  e : M
  s : M
  t : Valid false g e s
  H : M
  B : M
  h : M
  k : M
  r : M
  base : Column t H B
  kh : k ≤ h
  rh : r < h
  L : Slots t (point t B H)
  A : RankTest L k
  P : Premises L r

namespace Layout
variable (D : Layout M)

def atColumn (n U a : M) : Prop :=
  (∃ S x W, Available D.t D.H D.h D.B S ∧ Pair D.t D.h n S x U W) ∧
    D.L.valid (point D.t U 0) a ∧ D.A.holds U a

/-- Starting l+1+j edges from the end, the alternatives concern two
different configurations. Only the positive-command case uses the
advanced assignment and the final j edges. -/
theorem advance (l j : M) {U a : M} (good : D.atColumn (l+1+j) U a) :
    ∃ X b, D.atColumn j X b ∧
      (¬D.P.command.holds X b → Realized D.A D.P D.h l) := by
  obtain ⟨⟨S,x,W,av,pa⟩,ha,old⟩ := good
  obtain ⟨X,head,tail⟩ := pa.advance (show l+1 ≤ l+1+j from le_self_add)
  rw [add_tsub_cancel_left] at tail
  have past : Pair D.t D.h (l+1) S x U X := by
    obtain ⟨v,t,O,Z,f,g,q,u,w,_⟩ := pa
    exact ⟨v,t,O,Z,f,g,q,u,w,head⟩
  have start := (past.available av).start
  have le := D.t.table.le_of_lt (head.edge.sep zero_le zero_le)
  have ok := D.L.extend_valid ha le head.target.start
  have stayed := D.A.pass_chain head D.kh start ha old
  refine ⟨_,_,⟨⟨_,_,_,av,tail⟩,ok,stayed⟩,fun bad => ?_⟩
  exact (not_not.mp ((not_congr (D.P.command_iff _ _)).mp bad)).on_pair
    D.A ha D.base av past D.rh D.kh old

theorem no_conflict {n U a z : M} (good : D.atColumn n U a)
    (cmd : D.P.command.holds U a) (sat : D.P.sat U a z) : False := by
  obtain ⟨⟨_,_,_,_,p⟩,valid,_⟩ := good
  exact D.P.deny (p.future.source.truncate (lt_iff_succ_le.mp D.rh)) valid cmd z sat

/-- The rule against a simultaneous named instance, at a single assignment. -/
def Sound (T : Trials M) (need c pkg : M) : Prop :=
  ∃ h l, ∀ w, T.room h l w → T.fits need w → T.fits pkg w →
    ∃ (D : Layout M) (n U a z : M), D.atColumn n U a ∧ D.P.sat U a z ∧
      (T.sat w c → D.P.command.holds U a)

/-- How to read a long trial of u and write back the two possible outputs.
The extended state includes the old names. In particular, decoding must
also preserve retained records. No selection or openness occurs here. -/
def Encodes (T : Trials M) (u c pkg : M) : Prop :=
  ∀ h l i j, ∃ H L, ∀ w, T.room H L w → T.fits u w →
    ∃ (D : Layout M) (U a : M), D.atColumn (l+1+j) U a ∧
      (∀ X b, D.atColumn j X b →
        ∃ v, T.room i j v ∧ T.fits u v ∧ (D.P.command.holds X b → T.sat v c)) ∧
      (∀ X b z, D.atColumn l X b → D.P.sat X b z →
        ∃ v, T.room h l v ∧ T.fits (u ∪ pkg) v)

/-- The arbitrary tuple fresh in the proof may be read off the compressed
trial. Its name package is fixed before considering any of the four bounds. -/
theorem alternative {T : Trials M} {u c pkg : M} (hu : T.Open u)
    (enc : Encodes T u c pkg) : T.Open (u ∪ pkg) ∨ T.Open (insert c u) := by
  apply T.compress hu
  intro h l i j
  obtain ⟨H,L,read⟩ := enc h l i j
  refine ⟨H,L,fun w cap fit => ?_⟩
  obtain ⟨A,_,_,start,write,extend⟩ := read w cap fit
  obtain ⟨X,b,endAt,recover⟩ := A.advance l j start
  obtain ⟨v,room,old,cmd⟩ := write X b endAt
  refine ⟨v,room,old,fun bad => ?_⟩
  obtain ⟨S,x,U,W,a,z,av,pa,ha,tests,sat⟩ := recover (fun x => bad (cmd x))
  exact extend U a z ⟨⟨S,x,W,av,pa⟩,ha,tests⟩ sat

end Layout
end Cardinals.Triples.Selection
end
