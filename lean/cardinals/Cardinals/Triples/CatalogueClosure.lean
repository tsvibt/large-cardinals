module

public import Cardinals.Triples.Catalogue
public import Cardinals.Triples.OrdinalBox
public import Cardinals.Triples.SequenceOrderRun

/-! A fixed instruction has only a set of possible predecessors. In a ZF
model, the enumeration eventually supplies every requested output. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Catalogue
open OrdinalRun

set_option maxHeartbeats 2800000

variable {V : Type*} [SetStructure V] [Nonempty V] {P : Program} {f g x y a b c d : V}

section Z
variable [V↓[ℒₛₑₜ] ⊧* 𝗭] (det : Deterministic V P)

def Listed (P : Program) (x : V) := ∃ a : V, At (step P) a x

instance listed_def (P : Program) : ℒₛₑₜ-predicate[V] (Listed P) := by
  unfold Listed
  definability

theorem listed_of_mem (h : Run (step P) f) (m : x ∈ range f) : Listed P x := by
  obtain ⟨b,hb⟩ := mem_range_iff.mp m
  exact ⟨b,f,h,h.1.lt_lh_of_mem hb,value_of_mem h.1 hb⟩

include det

theorem no_earlier (u : At (step P) a x) (v : At (step P) b x) : a ∉ b := by
  rintro ab
  obtain ⟨g,h,rfl,next⟩ := at_iff_step.mp v
  have eq := At.unique (functional det) (show At (step P) a (g ‘ a) from ⟨g,h,ab,rfl⟩) u
  exact ((step_iff _ _ _).mp next).fresh
    (mem_range_iff.mpr ⟨_,eq ▸ value_mem h.1 ab⟩)

theorem injective (a b x : V) (u : At (step P) a x) (v : At (step P) b x) : a = b := by
  have ord (i : V) (h : At (step P) i x) : IsOrdinal i := by
    obtain ⟨_,_,hi,_⟩ := h
    exact Seq.isOrdinal_of_mem_lh hi
  have := ord a u
  have := ord b v
  exact ((IsOrdinal.mem_trichotomy a b).resolve_left (no_earlier det u v)).resolve_right
    (no_earlier det v u)

theorem pending_unique (s : Seq f) (u : Pending P f a b c d x) (v : Pending P f a b c d y) :
    x = y := by
  obtain ⟨ha,hb,hc,hd,hx,_⟩ := u
  rw [← lh_before s ha] at hb hc hd
  exact (det _ (seq_before s ha) _ hb _ hc _ hd).unique hx v.2.2.2.2.1

end Z

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (det : Deterministic V P)
include det

/-- Extend a prescribed run until every listed object from the set B
has already appeared. -/
theorem extend_cover (_hf : Run (step P) f) (B : V) :
    ∃ g : V, Run (step P) g ∧ lh f ∈ lh g ∧ ∀ x ∈ B, Listed P x → x ∈ range g := by
  obtain ⟨α,o,bound⟩ := indices_bounded B (injective det)
  have ol := isOrdinal_lh f
  obtain ⟨β,ob,fβ,ab⟩ : ∃ β : V, IsOrdinal β ∧ lh f ∈ β ∧ α ⊆ β := by
    rcases IsOrdinal.mem_trichotomy (lh f) α with lt|eq|gt
    · exact ⟨α,o,lt,subset_refl _⟩
    · exact ⟨succ (lh f),inferInstance,by simp,fun i hi => mem_succ_iff.mpr (.inr (eq ▸ hi))⟩
    exact ⟨succ (lh f),inferInstance,by simp,fun i hi => mem_succ_iff.mpr (.inr (ol.transitive _ gt i hi))⟩
  obtain ⟨g,hg,rfl⟩ := exists_run (functional det) (total P) ob
  refine ⟨g,hg,fβ,?_⟩
  rintro x hx ⟨i,hi⟩
  have ig := ab _ (bound _ hx i hi)
  have eq := At.unique (functional det) (show At (step P) i (g ‘ i) from ⟨g,hg,ig,rfl⟩) hi
  exact mem_range_iff.mpr ⟨i,eq ▸ value_mem hg.1 ig⟩

/-- A permanently pending request forces every later new entry into
a single set of earlier possible outputs. -/
theorem exhaust (hf : Run (step P) f) (h : Pending P f a b c d x) : Listed P x := by
  by_contra missing
  obtain ⟨B,bound⟩ := bound_box (lh f) (Pending P f) (pending_def P f)
    (fun _ _ _ _ _ _ _ _ _ _ => pending_unique det hf.1)
  obtain ⟨g,hg,fg,cover⟩ := extend_cover det hf B
  have sf := (isOrdinal_lh g).transitive _ fg
  have eq := Run.initial (functional det) hf hg sf
  have same (u : V) (hu : u ∈ lh f) : g ↾ u = f ↾ u :=
    (restrict_restrict_of_subset (R := g) ((isOrdinal_lh f).transitive _ hu)).symm.trans
      (congrArg (· ↾ u) eq)
  have still : Pending P g a b c d x := by
    refine ⟨sf _ h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_,fun m => missing (listed_of_mem hg m)⟩
    rw [same _ h.1]
    exact h.2.2.2.2.1
  obtain ⟨z,n⟩ := total P g hg.1
  have seen : Listed P z := ⟨_,at_iff_step.mpr ⟨g,hg,rfl,n⟩⟩
  have fresh := ((step_iff _ _ _).mp n).fresh
  rcases (step_iff _ _ _).mp n with ⟨i,j,k,l,p,least⟩ | ⟨no,_⟩
  · have old : i ∈ lh f := by
      rcases (isOrdinal_lh g).trichotomy i p.1 a still.1 with lt|rfl|gt
      · exact (isOrdinal_lh f).transitive _ h.1 _ lt
      · exact h.1
      exact (least _ _ _ _ _ still (.inl gt)).elim
    have lt := (isOrdinal_lh f).transitive i old
    apply fresh
    refine cover z (bound i old j (lt _ p.2.1) k (lt _ p.2.2.1) l (lt _ p.2.2.2.1) z
      ⟨old,p.2.1,p.2.2.1,p.2.2.2.1,?_,?_⟩) seen
    · rw [← same _ old]
      exact p.2.2.2.2.1
    intro m
    rw [← eq] at m
    obtain ⟨u,hu⟩ := mem_range_iff.mp m
    exact fresh (mem_range_iff.mpr ⟨u,(mem_restrict_iff.mp hu).1⟩)
  exact no ⟨_,_,_,_,_,still⟩

/-- Each operation on an initial part is eventually executed, unless
its output has already occurred. -/
theorem closed (hf : Run (step P) f) (hb : b ∈ lh f) (hc : c ∈ lh f)
    (hd : d ∈ lh f) (hx : V ⊧/![f,b,c,d,x] P) : Listed P x := by
  obtain ⟨g,hg,fg,_⟩ := extend_cover det hf ∅
  by_cases m : x ∈ range g
  · exact listed_of_mem hg m
  apply exhaust det hg (a := lh f) (b := b) (c := c) (d := d)
  rw [Pending,Run.initial (functional det) hf hg ((isOrdinal_lh g).transitive _ fg)]
  exact ⟨fg,hb,hc,hd,hx,m⟩

theorem inputs (hx : Listed P x) (hy : Listed P y) (o : IsOrdinal d) :
    ∃ f : V, Run (step P) f ∧ d ∈ lh f ∧
      (∃ b ∈ lh f, f ‘ b = x) ∧ ∃ c ∈ lh f, f ‘ c = y := by
  obtain ⟨g,hg,len⟩ := exists_run (functional det) (total P) o
  obtain ⟨f,hf,gf,cover⟩ := extend_cover det hg (doubleton x y)
  have pick (u : V) (hu : u ∈ doubleton x y) (h : Listed P u) : ∃ i ∈ lh f, f ‘ i = u := by
    obtain ⟨i,hi⟩ := mem_range_iff.mp (cover u hu h)
    exact ⟨i,hf.1.lt_lh_of_mem hi,value_of_mem hf.1 hi⟩
  exact ⟨f,hf,len ▸ gf,pick x (by simp) hx,pick y (by simp) hy⟩

end Cardinals.Triples.Catalogue
end
