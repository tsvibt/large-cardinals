module
public import ReplaySteel.Limits

@[expose] public section

/-! Build a free ultrafilter internally. Enumerate the subsets of ω in
well-order and maintain a directed base. At each stage adjoin intersections
with the next set if all of them remain nonempty. -/

open FirstOrder FirstOrder.Language SetModel
namespace ReplaySteel.Internal
noncomputable section
open Classical
universe u
variable {V : Type u} [L.Structure V] [IsZFC V] {m : ℕ}

namespace Base

def Good (B : V) : Prop :=
  (∀ a, a ∈ B → a ⊆ (omega : V)) ∧
  ∀ a, a ∈ B → ∀ b, b ∈ B → ∃ c, c ∈ B ∧ c ⊆ a ∧ c ⊆ b ∧ c ≠ ∅

def tailSet (j : V) : V := sep omega fun n => j ∈ n

def initial (V : Type u) [L.Structure V] [IsZFC V] : V :=
  repl omega (tailSet : V → V)

theorem tail_mem {j : V} (hj : j ∈ (omega : V)) : tailSet j ∈ initial V :=
  mem_repl_of_mem hj (by unfold tailSet; prove_def)

theorem initial_good : Good (initial V) := by
  have sub {i j : V} (hi : i ∈ (omega : V)) (h : i ⊆ j) : tailSet j ⊆ tailSet i := by
    intro n hn
    rw [tailSet,mem_sep] at hn ⊢
    exact ⟨hn.1,(isOrd_of_mem_omega hi).mem_of_subset_of_mem (isOrd_of_mem_omega hn.1) h hn.2⟩
  constructor
  · intro a ha
    rw [initial,mem_repl (by unfold tailSet; prove_def)] at ha
    obtain ⟨j,_,rfl⟩ := ha
    intro n hn
    rw [tailSet,mem_sep] at hn
    exact hn.1
  intro a ha b hb
  rw [initial,mem_repl (by unfold tailSet; prove_def)] at ha hb
  obtain ⟨i,hi,rfl⟩ := ha
  obtain ⟨j,hj,rfl⟩ := hb
  have hk := isOrd_omega.union_mem hi hj
  refine ⟨_,tail_mem hk,sub hi (fun _ h => mem_union.2 (.inl h)),
    sub hj (fun _ h => mem_union.2 (.inr h)),nonempty_iff.2 ⟨succ (i ∪ j),?_⟩⟩
  rw [tailSet,mem_sep]
  exact ⟨succ_mem_omega hk,mem_succ.2 (.inr rfl)⟩

def Compatible (B X : V) : Prop := ∀ a, a ∈ B → a ∩ X ≠ ∅

def grow (B X : V) : V :=
  if Compatible B X then B ∪ repl B (fun a => a ∩ X) else B

theorem incl (B X : V) : B ⊆ grow B X := by
  unfold grow
  split
  · exact fun _ ha => mem_union.2 (.inl ha)
  · exact Subset.refl _

theorem grow_good {B : V} (h : Good B) (X : V) : Good (grow B X) := by
  by_cases ok : Compatible B X
  · have add {a : V} (ha : a ∈ B) : a ∩ X ∈ grow B X := by
      rw [grow,ite_eq_left ok,mem_union]
      exact .inr (mem_repl_of_mem ha)
    have rep {a : V} (ha : a ∈ grow B X) : ∃ b, b ∈ B ∧ (a = b ∨ a = b ∩ X) := by
      rw [grow,ite_eq_left ok,mem_union,mem_repl] at ha
      rcases ha with ha | ⟨b,hb,e⟩
      · exact ⟨a,ha,.inl rfl⟩
      · exact ⟨b,hb,.inr e⟩
    constructor
    · intro a ha n hn
      obtain ⟨b,hb,rfl | rfl⟩ := rep ha
      · exact h.1 _ hb n hn
      · exact h.1 _ hb n (mem_inter.1 hn).1
    intro a ha b hb
    obtain ⟨p,hp,ea⟩ := rep ha
    obtain ⟨q,hq,eb⟩ := rep hb
    obtain ⟨c,hc,cp,cq,_⟩ := h.2 _ hp _ hq
    have sub {x y : V} (s : c ⊆ x) (e : y = x ∨ y = x ∩ X) : c ∩ X ⊆ y := by
      intro n hn
      obtain ⟨u,v⟩ := mem_inter.1 hn
      rcases e with rfl | rfl
      · exact s n u
      · exact mem_inter.2 ⟨s n u,v⟩
    exact ⟨_,add hc,sub cp ea,sub cq eb,ok _ hc⟩
  rw [grow,ite_eq_right ok]
  exact h

def step (f α g : V) : V :=
  grow (initial V ∪ bigU α (app g)) (app f α)

def stage (f α : V) : V := recV (step f) α

@[defn] theorem dtStage {f a : (Fin m → V) → V} (hf : DT f) (ha : DT a) :
    DT fun c => stage (f c) (a c) := by unfold stage step grow Compatible; prove_def

def prior (f α : V) : V := initial V ∪ bigU α (stage f)

theorem stage_eq (f α : V) : stage f α = grow (prior f α) (app f α) := by
  have eq : bigU α (app (lam α (stage f))) = bigU α (stage f) := by
    apply SetModel.ext
    intro z
    rw [mem_bigU,mem_bigU]
    exact exists_congr fun i => and_congr_right fun hi => by rw [app_lam hi]
  rw [stage,recV_eq α (H := step f) (by unfold step grow Compatible; prove_def)]
  change grow (initial V ∪ bigU α (app (lam α (stage f)))) (app f α) = _
  rw [eq,prior]

theorem earlier (f : V) {i j : V} (h : i ∈ j) : stage f i ⊆ prior f j := by
  intro a ha
  rw [prior,mem_union,mem_bigU]
  exact .inr ⟨i,h,ha⟩

theorem persist (f j : V) : prior f j ⊆ stage f j := by
  rw [stage_eq]
  exact incl _ _

theorem init_sub (f j : V) : initial V ⊆ prior f j := fun _ h => mem_union.2 (.inl h)

theorem prior_good (f : V) {α : V} (hα : IsOrd α) : Good (prior f α) := by
  refine IsOrd.induction (P := fun i => Good (prior f i)) ?_ hα
    (by unfold Good prior; prove_def)
  intro j hj ih
  have good (i : V) (hi : i ∈ j) : Good (stage f i) := by
    rw [stage_eq]
    exact grow_good (ih i hi) _
  have join {a b : V} (ha : a ∈ prior f j) (hb : b ∈ prior f j) :
      ∃ B, Good B ∧ B ⊆ prior f j ∧ a ∈ B ∧ b ∈ B := by
    rw [prior,mem_union,mem_bigU] at ha hb
    rcases ha with ha | ⟨i,hi,ha⟩ <;> rcases hb with hb | ⟨k,hk,hb⟩
    · exact ⟨_,initial_good,init_sub f j,ha,hb⟩
    · exact ⟨_,good k hk,earlier f hk,persist f k a (init_sub f k a ha),hb⟩
    · exact ⟨_,good i hi,earlier f hi,ha,persist f i b (init_sub f i b hb)⟩
    · rcases (hj.mem hi).trichotomy (hj.mem hk) with lt | rfl | lt
      · exact ⟨_,good k hk,earlier f hk,persist f k a (earlier f lt a ha),hb⟩
      · exact ⟨_,good i hi,earlier f hi,ha,hb⟩
      · exact ⟨_,good i hi,earlier f hi,ha,persist f i b (earlier f lt b hb)⟩
  constructor
  · intro a ha
    obtain ⟨_,g,_,t,_⟩ := join ha ha
    exact g.1 _ t
  intro a ha b hb
  obtain ⟨_,g,s,x,y⟩ := join ha hb
  obtain ⟨c,hc,t⟩ := g.2 _ x _ y
  exact ⟨c,s c hc,t⟩

def generated (B : V) : V :=
  sep (power (omega : V)) fun X => ∃ a, a ∈ B ∧ a ⊆ X

theorem gen {B X : V} : X ∈ generated B ↔ X ⊆ (omega : V) ∧ ∃ a, a ∈ B ∧ a ⊆ X := by
  rw [generated,mem_sep,mem_power]

end Base

open Base in
theorem exists_free : ∃ U : V, Free U := by
  obtain ⟨α,f,hα,hf,ranf,_⟩ := exists_ordinal_enum (power (omega : V))
  let B := prior f α
  have g : Good B := prior_good f hα
  have basic {a : V} (ha : a ∈ B) : a ∈ generated B :=
    gen.2 ⟨g.1 _ ha,a,ha,Subset.refl _⟩
  refine ⟨generated B,?_,fun j hj => basic (init_sub f α _ (tail_mem hj))⟩
  constructor
  · exact fun _ hx => (gen.1 hx).1
  · intro X Y hx s hy
    obtain ⟨_,a,ha,t⟩ := gen.1 hx
    exact gen.2 ⟨hy,a,ha,fun n hn => s n (t n hn)⟩
  · intro X Y hx hy
    obtain ⟨sx,a,ha,ax⟩ := gen.1 hx
    obtain ⟨_,b,hb,by'⟩ := gen.1 hy
    obtain ⟨c,hc,ca,cb,_⟩ := g.2 _ ha _ hb
    exact gen.2 ⟨fun n hn => sx n (mem_inter.1 hn).1,c,hc,fun n hn =>
      mem_inter.2 ⟨ax n (ca n hn),by' n (cb n hn)⟩⟩
  · intro X hx
    have hr : X ∈ ran f := ranf.symm ▸ mem_power.2 hx
    obtain ⟨i,hi⟩ := mem_ran.1 hr
    have hi' := (opair_mem_prod.1 (hf.1 _ hi)).1
    have e := (hf.opair_mem_iff hi').1 hi
    by_cases ok : Compatible (prior f i) X
    · left
      have ha := init_sub f i _ (tail_mem (V := V) empty_mem_omega)
      refine gen.2 ⟨hx,tailSet ∅ ∩ X,earlier f hi' _ ?_,fun _ hn => (mem_inter.1 hn).2⟩
      rw [stage_eq,← e,grow,ite_eq_left ok,mem_union]
      exact .inr (mem_repl_of_mem ha)
    right
    unfold Compatible at ok
    push Not at ok
    obtain ⟨a,ha,miss⟩ := ok
    have hb : a ∈ B := earlier f hi' _ (persist f i a ha)
    refine gen.2 ⟨fun _ hn => (mem_sdiff.1 hn).1,a,hb,fun n hn =>
      mem_sdiff.2 ⟨g.1 _ hb n hn,fun nx => ?_⟩⟩
    have t := mem_inter.2 ⟨hn,nx⟩
    rw [miss] at t
    exact notMem_empty _ t
  · intro h
    obtain ⟨_,a,ha,s⟩ := gen.1 h
    obtain ⟨c,_,t,_,ne⟩ := g.2 _ ha _ ha
    exact ne (eq_empty_iff.2 fun n hn => notMem_empty n (s n (t n hn)))

end
end ReplaySteel.Internal
