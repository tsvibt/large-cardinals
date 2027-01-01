module

public import Cardinals.Triples.OnePairBackward
public import Cardinals.Triples.PhysicalSigns

/-!
# The two finite exclusions on selected physical records

A positive reading and its rejection are ordinary tokens. For the
formula, use the opposite guarded sign as the selected complement.
Thus no arithmetic predicate for eventual readings, choice of an
extra positive token, or change to the request scheduler is needed.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.OnePair
open Language

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {q : Bool} {g e s H h l r O D U W X Y T B p u v z : V}
    {t : Valid q g e s} {b a x y : Labels s}
    {L K : Slots t b} {R : Comparison K} {low : RankTest K 1}
    {A N : RankTest (L.prod K) r}

/-- One realization of the past, the late input, and a long enough
future. Its codes, ranks, edge count and even table can vary between
trials. The incompatibility premise concerns only formula signs. -/
structure Query (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  g : M
  e : M
  s : M
  t : Valid false g e s
  B : M
  H : M
  h : M
  r : M
  l : M
  O : M
  D : M
  T : M
  W : M
  p : M
  u : M
  a : Labels s
  L : Slots t (point t B H)
  K : Slots t (point t B H)
  R : Comparison K
  low : RankTest K 1
  params : RankTest L r
  pos : RankTest (L.prod K) r
  neg : RankTest (L.prod K) r
  ir : 1+1 ≤ r
  rh : r < h
  base : Column t H B
  av : Available t H h B O
  old : Edge t h O D
  into : Edge t h D T
  path : Chain t h (l+1) T W
  ba : t.table.lt (point t B H) a
  cut : t.table.le a (point t O 0)
  hp : L.valid (point t O 0) p
  hu : K.valid (point t T 0) u
  roll : Rollback R a (point t T 0) u
  tr : TransitiveAt R
  up : Increasing R pos
  down : Increasing R neg
  no : Excludes params low pos neg h l
  qualified : params.holds T (L.extend (point t O 0) (point t T 0) p)
  good : low.holds T u

namespace Query

variable (d : Query V)

def yes := d.pos.holds d.T ⟪d.L.extend (point d.t d.O 0) (point d.t d.T 0) d.p,d.u⟫

def opposite := d.neg.holds d.T ⟪d.L.extend (point d.t d.O 0) (point d.t d.T 0) d.p,d.u⟫

def reads := Read d.R d.low d.neg d.a d.O d.D d.p d.T d.u

/-- Only this consequence of a true rank-three denial is used. The
action fixes the saved record below T₀. It may move T₀ itself. -/
def denied :=
  ∀ f : Action d.t (point d.t d.B d.H), d.t.table.Fix f.fn (point d.t d.T 0) →
    f.fn (point d.t d.T (1+1+1)) ≠ d.t.table.e →
    ∀ X, Column d.t (1+1) X → f.Sends (1+1) d.T X →
      ¬Read d.R d.low d.neg d.a d.O d.D d.p X
        (d.K.extend (point d.t d.T 0) (point d.t X 0) d.u)

theorem identity (no : d.denied) : ¬d.reads := by
  have high := lt_iff_succ_le.mp (lt_of_le_of_lt d.ir d.rh)
  have col := d.into.target
  let f := Action.unit d.t (point d.t d.B d.H)
  have fixed : d.t.table.Fix f.fn (point d.t d.T 0) := by
    intro x _
    rw [show f.fn x = x from Action.unit_apply _ _ _]
    exact d.t.table.tie_refl _
  have live : f.fn (point d.t d.T (1+1+1)) ≠ d.t.table.e := by
    simpa only [f,Action.unit_apply] using (col.truncate high).visible
  have sends : f.Sends (1+1) d.T d.T := by
    intro i _
    rw [show f.fn (point d.t d.T i) = point d.t d.T i from Action.unit_apply _ _ _]
    exact d.t.table.tie_refl _
  have hit := no f fixed live d.T (col.truncate (d.ir.trans d.rh.le)) sends
  rw [d.K.extend_tied d.hu (d.t.table.tie_refl _) col.start] at hit
  exact hit

theorem first (test : d.yes) (no : d.denied) : False := by
  have hit := forward d.ir d.rh.le d.base d.av d.old d.into d.cut d.hp d.hu
    d.roll d.tr d.up d.no d.qualified test d.path
  have high := lt_iff_succ_le.mp (lt_of_le_of_lt d.ir d.rh)
  obtain ⟨_,_,v,fix,sent,cap⟩ := d.path.edge.at_pos (lt_add_one (1+1)) high
  let f : Action d.t (point d.t d.B d.H) :=
    .of_fix v fix ((d.av.next d.old).next d.into).start
  have vis : f.fn (point d.t d.T (1+1+1)) ≠ d.t.table.e :=
    d.t.table.tie_ne_of_le (d.t.table.le_trans
      (f.map.le (d.t.table.le_of_lt (d.path.edge.sep high (d.ir.trans d.rh.le)))) cap)
      (d.path.target.truncate high).visible
  exact no f fix vis d.W (d.path.target.truncate (d.ir.trans d.rh.le)) sent hit

theorem second (hit : d.reads) (test : d.opposite) : False :=
  backward d.ir d.rh d.old d.into d.ba d.cut d.hp d.hu d.roll d.down d.good test hit

end Query
end Cardinals.Triples.Code.Internal.OnePair

namespace Cardinals.Triples.Selection.Bounded.Store.PhysicalCell.Reading
open Code.Internal.OnePair

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : M}
    {a : Numeric.Extension n} {Q : Requests M}
    (r : Reading M) (d : Slots a Q)

/-- On a supported set of trials the two sign tokens, literal
reading and rejection refer to this same query. The implication
from the raw reading is needed even when its token is absent. -/
def Decodes (r : Reading M) (_d : Slots a Q) (z x y hit reject : M)
    (signs : SignCodes M) :=
  ((Rise.requests a Q).plan a.backend.trials).Supports ∅ (fun w =>
    ∃ q : Query M,
      (a.backend.trials.sat w signs.pos → q.yes) ∧
      (a.backend.trials.sat w signs.neg → q.opposite) ∧
      (a.backend.trials.sat w hit → q.reads) ∧
      (a.backend.trials.sat w reject → q.denied) ∧
      (r.read w (Rise.arg w z) (Rise.arg w x) (Rise.arg w y) → q.reads))

/-- The KB field is a selected complement. It can be filled by the
negative formula sign without identifying the two finite tests. -/
def ofQuery {z x y hit reject : M} {signs : SignCodes M} {P : Prop}
    (valid : ((Rise.requests a Q).plan a.backend.trials).Supports ∅ (fun w =>
      a.backend.trials.sat w hit → r.test w (Rise.arg w z) (Rise.arg w x) (Rise.arg w y)))
    (data : d.lt (cell d x) (cell d z) → d.lt (cell d y) (cell d z) →
      Reads ((Rise.requests a Q).chosen a.backend.trials ∅) signs P ∧
      Rejects ((Rise.requests a Q).chosen a.backend.trials ∅) reject hit ∧
      r.Decodes d z x y hit reject signs) :
    r.Signs d z x y P where
  R := hit
  KR := reject
  B := signs.pos
  KB := signs.neg
  valid := valid
  low left right := by
    obtain ⟨truth,kr,guard,all,h,l,decode⟩ := data left right
    refine ⟨⟨guard,all,h,l,?_⟩,truth.pos,kr,?_,⟨guard,all,h,l,?_⟩,⟨guard,all,h,l,?_⟩⟩
    · intro w room fit neg read
      obtain ⟨q,_,_,_,fail,pos⟩ := decode w room fit
      exact q.identity (fail neg) (pos read)
    · simpa only [Rejects,Denies,forall_eq] using truth.complement
    · intro w room fit yes no
      obtain ⟨q,pos,_,_,fail,_⟩ := decode w room fit
      exact q.first (pos yes) (fail no)
    · intro w room fit yes no
      obtain ⟨q,_,neg,pos,_,_⟩ := decode w room fit
      exact q.second (pos yes) (neg no)

end Cardinals.Triples.Selection.Bounded.Store.PhysicalCell.Reading
end
