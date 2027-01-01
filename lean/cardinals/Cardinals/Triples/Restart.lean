module

public import Cardinals.Triples.Chains

/-!
# Geometric restart

The numerical chain of §5 of *Full-domain triples and iterated ineffability*
is first truncated, then transported. The transporting word acts on the
numerical chain only. Present means some endpoint is strictly below the
current time, equivalently the minimum endpoint is below it when a minimum
exists. This avoids choosing a minimizing representative.

Only the geometry and numerical support are treated here. Persistence of
label qualifications, tests and commands is a separate obligation.
-/
@[expose] public section
namespace Cardinals.Triples.Table
universe u
variable {α : Type u} {r : ℕ} (T : Table α r)
    {h H l n k : ℕ} {B S U V D : ℕ → α} {p t t' : α}

/-- A height-h column is available in the original height-H trial only
when its start is still above the *original* last base coordinate. -/
structure Available (H h : ℕ) (B U : ℕ → α) : Prop where
  height : h ≤ H
  start : T.lt (B H) (U 0)
  edge : T.Edge h B U

/-- The support test always uses height H-1, regardless of the number of
restarts already made. All words may be used in this test. -/
def Present (H : ℕ) (B : ℕ → α) (t : α) (n : ℕ) : Prop :=
  ∃ D, T.Chain (H-1) n B D ∧ T.lt (D (H-1)) t

variable {T : Table α r}

theorem Available.truncate (a : T.Available H h B U) (kh : k ≤ h) :
    T.Available H k B U := ⟨kh.trans a.height, a.start, a.edge.truncate kh⟩

theorem Available.next (a : T.Available H h B U) (e : T.Edge h U V) :
    T.Available H h B V := ⟨a.height, T.lt_trans a.start (e.sep bot_le bot_le), a.edge.trans e⟩

theorem Available.follow (a : T.Available H h B U) (g : T.Chain h n U V) :
    T.Available H h B V := by
  induction g with
  | nil => exact a
  | cons e _ ih => exact ih (a.next e)

theorem Present.mono (q : T.Present H B t n) (tt' : T.le t t') : T.Present H B t' n := by
  obtain ⟨D, g, bound⟩ := q
  exact ⟨D, g, T.lt_of_lt_of_le bound tt'⟩

/-- The edge witnesses continue to work if the earlier column is
replaced by a levelwise equivalent one. -/
theorem Edge.change_source (e : T.Edge h S V) (c : T.Column h U)
    (ties : ∀ i ≤ h, T.tie (S i) (U i)) : T.Edge h U V where
  source := c
  target := e.target
  gap := T.lt_of_le_of_lt (ties h le_rfl).2 e.gap
  at_pos i j ij jh := by
    obtain ⟨P,w,f,eq,cap⟩ := e.at_pos ij jh
    refine ⟨P,w,f.mono (ties 0 (Nat.zero_le _)).2,?_,cap⟩
    intro k ki
    have kh := ki.trans (ij.le.trans jh)
    exact T.tie_trans (w.map.tie (T.tie_symm (ties k kh))) (eq k ki)

/-- An admissible action fixes the base through the original height.
Availability persists even after several truncations. -/
theorem Available.image {f : α → α} (a : T.Available H h B U)
    (base : T.Column H B) (w : T.Word f)
    (fixed : ∀ x, T.le x (B H) → T.tie (f x) x) (live : f (U h) ≠ T.e) :
    T.Available H h B (f ∘ U) := by
  refine ⟨a.height, T.lt_of_lt_of_le a.start (w.extensive _), ?_⟩
  exact (a.edge.image w live).change_source a.edge.source
    (fun i ih => fixed _ (base.mono (ih.trans a.height) le_rfl))

/-- Split off k edges at the start, including both boundary cases. -/
theorem Chain.split_at (g : T.Chain h n U V) (kn : k ≤ n) :
    ∃ D, T.Chain h k U D ∧ T.Chain h (n-k) D V := by
  induction g generalizing k with
  | nil c =>
    obtain rfl : k = 0 := by omega
    exact ⟨_,.nil c,.nil c⟩
  | cons e tail ind =>
    cases k with
    | zero => exact ⟨_,.nil e.source,.cons e tail⟩
    | succ k =>
      obtain ⟨D,g,q⟩ := ind (Nat.le_of_succ_le_succ kn)
      exact ⟨_,.cons e g,by simpa only [Nat.succ_sub_succ_eq_sub] using q⟩

/-- Numerical support is an initial segment. -/
theorem Present.down (q : T.Present H B t n) (kn : k ≤ n) : T.Present H B t k := by
  obtain ⟨D,g,b⟩ := q
  obtain ⟨X,head,tail⟩ := g.split_at kn
  exact ⟨X,head,T.lt_of_le_of_lt tail.end_le b⟩

/-- A chain of length zero changes its endpoint along with the source. -/
theorem Chain.change_source (g : T.Chain h n S V) (c : T.Column h U)
    (ties : ∀ i ≤ h, T.tie (S i) (U i)) :
    ∃ R, T.Chain h n U R ∧ T.tie (V h) (R h) := by
  cases g with
  | nil => exact ⟨_, .nil c, ties h le_rfl⟩
  | cons e q => exact ⟨_, .cons (e.change_source c ties) q, T.tie_refl _⟩

/-- Spend one height to obtain n new edges. The proof puts no upper
bound on n in terms of h, H, or the length of an old future. -/
theorem Available.restart (a : T.Available H (h+1) B U) (q : T.Present H B (U 0) n) :
    ∃ R, T.Chain h n U R ∧ T.lt (R h) (U (h+1)) ∧ T.Available H h B R := by
  obtain ⟨D, g, bound⟩ := q
  have hh : h ≤ H-1 := by have := a.height; omega
  have short := g.truncate hh
  have below := T.lt_of_le_of_lt (g.target.mono hh le_rfl) bound
  obtain ⟨Q, w, _, eq, cap⟩ := a.edge.at_pos (Nat.lt_succ_self h) le_rfl
  have m := a.edge.target.mono (Nat.zero_le h) (Nat.le_succ h)
  have lim := T.le_trans (w.map.le m) cap
  have high := T.tie_ne_of_le lim a.edge.target.visible
  have last := T.lt_of_lt_of_le (w.map.strict below high) lim
  have image := short.image w (T.ne_of_lt last)
  have start := a.truncate (Nat.le_succ h)
  obtain ⟨R,chain,tie⟩ := image.change_source start.edge.target eq
  exact ⟨R, chain, T.lt_of_le_of_lt tie.2 last, start.follow chain⟩

/-- At full height the usual successor support follows by prepending
the truncated original edge to the new chain. -/
theorem Available.successor (a : T.Available (h+1) (h+1) B U)
    (q : T.Present (h+1) B (U 0) n) : T.Present (h+1) B (U (h+1)) (n+1) := by
  obtain ⟨R,chain,lt,_⟩ := a.restart q
  exact ⟨R, .cons (a.edge.truncate (Nat.le_succ h)) chain, lt⟩

/-- The entire geometric past is retained at the shorter height.
Only the old future is discarded. -/
theorem Pair.restart (pair : T.Pair (h+1) l S p U V) (a : T.Available H (h+1) B S)
    (q : T.Present H B (U 0) n) :
    ∃ R, T.Pair h n S p U R ∧ T.lt (R h) (U (h+1)) ∧ T.Available H h B S := by
  obtain ⟨tie, edge, fromO, fromPO, _⟩ := pair
  obtain ⟨R,chain,bound,_⟩ := ((a.next edge).next fromO).restart q
  have le := Nat.le_succ h
  exact ⟨R, ⟨tie, edge.truncate le, fromO.truncate le, fromPO.truncate le, chain⟩,
    bound, a.truncate le⟩

/-- Advance the present by any number of edges, carrying both edges
from the past. -/
theorem Pair.advance (pair : T.Pair h l S p U V) (kl : k ≤ l) :
    ∃ D, T.Chain h k U D ∧ T.Pair h (l-k) S p D V := by
  obtain ⟨tie, edge, fromO, fromPO,g⟩ := pair
  obtain ⟨D, head, tail⟩ := g.split_at kl
  exact ⟨D, head, tie, edge, head.next fromO, head.next fromPO, tail⟩

/-- In the second restart, the support m can be chosen at the new
present D. No comparison between m and the first allocation n is used. -/
theorem Pair.two_restarts (pair : T.Pair (h+2) l S p U V) (a : T.Available H (h+2) B S)
    (q : T.Present H B (U 0) n) :
    ∃ R, T.Pair (h+1) n S p U R ∧ T.lt (R (h+1)) (U (h+2)) ∧
      ∀ k ≤ n, ∃ D, T.Chain (h+1) k U D ∧ T.Pair (h+1) (n-k) S p D R ∧
        ∀ m, T.Present H B (D 0) m → ∃ Z,
          T.Pair h m S p D Z ∧ T.lt (Z h) (D (h+1)) ∧ T.Available H h B S := by
  obtain ⟨R,first,bound,start⟩ := pair.restart a q
  refine ⟨R,first,bound,?_⟩
  intro k kn
  obtain ⟨D,head,tail⟩ := first.advance kn
  exact ⟨D,head,tail,fun _ present => tail.restart start present⟩

namespace IsF
variable {ι : Type*} [LinearOrder ι] {m : ι → α} {I : ℕ → ι}

/-- Each extra allocation prepends one more edge before the paired
configuration. These edges will certify admission of an initial number. -/
theorem prepended (hf : T.IsF m) (pos : 0 < h)
    (inc : ∀ i j, i < j → j ≤ lastMark h (l+3+n) → I i < I j) :
    ∃ D S p U V, T.Chain h n (m ∘ I) D ∧ T.Edge h D S ∧ T.Pair h l S p U V ∧
      T.lt (V h) (m (I (lastMark h (l+3+n)))) := by
  induction n with
  | zero =>
    obtain ⟨S,p,U,V,edge,pair,bound⟩ := hf.paired pos inc
    exact ⟨_,_,_,_,_,.nil edge.source,edge,pair,bound⟩
  | succ n ind =>
    obtain ⟨D,S,p,U,V,g,e,pair,bound⟩ :=
      ind (fun _ _ ij jd => inc _ _ ij (jd.trans (lastMark_mono _ _)))
    obtain ⟨q, _, eq, limit⟩ := hf.allocate pos inc (T.le_of_lt bound)
    have high := T.lt_of_le_of_lt (T.extensive _ _) limit
    have w : T.Word (T.op q) := .single q
    have image := pair.image w (T.ne_of_lt high)
    have edge := e.image w image.2.1.source.visible
    exact ⟨_,_,_,_,_,.cons eq (g.image w edge.source.visible),edge,image,high⟩

/-- With n additional allocations, the pair is available and n is already
present at the start of its future. This is independent of that future's length. -/
theorem paired_supported {k : ℕ} {m : Fin k → α} (hf : T.IsF m) (pos : 0 < h)
    (enough : h+1 + (l+3+n)*(2*h+4) ≤ k) :
    ∃ B S p U V, (∀ i ≤ h, ∃ hi : i < k, B i = m ⟨i, hi⟩) ∧
      T.Available h h B S ∧ T.Pair h l S p U V ∧ T.Present h B (U 0) n := by
  let I : ℕ → Fin k := fun i => if hi : i < k then ⟨i,hi⟩ else ⟨0, by omega⟩
  have inc (i j) (ij : i < j) (lim : j ≤ lastMark h (l+3+n)) : I i < I j := by
    unfold lastMark at lim
    have jk : j < k := by omega
    simp [I, jk, ij.trans jk, ij]
  obtain ⟨D,S,p,U,V,g,e,pair,_⟩ := hf.prepended pos inc
  have base : T.Edge h (m ∘ I) S := by
    have compose {b d : ℕ → α} {j : ℕ} (chain : T.Chain h j b d)
        (edge : T.Edge h d S) : T.Edge h b S := by
      induction chain with
      | nil => exact edge
      | cons left _ ih => exact left.trans (ih edge)
    exact compose g e
  have future := (e.trans pair.2.1).trans pair.2.2.1
  have sub : h - 1 ≤ h := Nat.sub_le _ _
  refine ⟨_,_,_,_,_,?_,⟨le_rfl,base.gap,base⟩,pair,D,g.truncate sub,future.sep sub bot_le⟩
  intro i ih
  have hi : i < k := by omega
  exact ⟨hi, by simp [I, hi]⟩

end IsF
end Cardinals.Triples.Table
