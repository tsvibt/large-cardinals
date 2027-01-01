module

public import Cardinals.Triples.BoundedPresent
public import Cardinals.Triples.BoundedLower

/-!
# Applying the numerical decoder to F

The seed realizes the declarations through the initial reserve
with their literal values. At later stages every bounded search
on declared parameters has a selected answer. Neither fact needs
a comparison between the interpreted and source arithmetic.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic Cardinals.Triples.Reflection

namespace Cardinals.Triples.Selection
open Language FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open Reflection SetTheory
open scoped FFL.FirstOrder.Bounding

namespace Bounded.Store
open IsMapping

namespace GroundCode

theorem seed {n h l w : M} (hr : Ground.Room n h l w) (A y : M) :
    ∃ v, Ground.Room n h l v ∧ (∀ i, value v i = zget A i) ∧
      ∀ i ≤ n, live (core v) i := by
  obtain ⟨H,L,g,e,s,B,_,hH,lL,_,d,S,x,U,W,_,_,all⟩ := Ground.seed hr
  let v := ⟪H,L,g,e,s,B,⟪U,y⟫,A⟫
  have room : Ground.Room n h l v := ⟨H,L,g,e,s,B,_,hH,lL,d,rfl⟩
  refine ⟨v,room,fun i => ?_,fun i hi => ?_⟩
  · simp only [value,v,tail,pi₂_pair]
  apply (live_iff (valid room) i).mpr
  change Code.Internal.Present (valid room) (π₁ (core v)) (base (core v))
    (Code.Internal.coord (valid room) (current (core v)) 0) i
  simpa only [v,core,setTail,graph,unit,carrier,base,current,tail,pi₁_pair,pi₂_pair] using all i hi

theorem declarations_open {n : M} (t : Tags M) {rest : M → M → Prop}
    (dt : ℒₒᵣ-relation rest) (loc : Local rest) (f : M↓[ℒₒᵣ] ⊧ F)
    {g : M} (names : ∀ p ∈ g, ∃ i ≤ n, p = ⟪t.decl,i⟫) :
    (backend n t rest dt loc).trials.Open g := by
  let a := backend n t rest dt loc
  have empty := Ground.open_of_f n a.dispatch a.dispatch_def f
  have deq : ℒₒᵣ-relation[M] (fun i y => y = i) := by definability
  obtain ⟨A,hA⟩ := Code.Internal.array_choice deq
    (show ∀ i < n+1, ∃ y, y = i from fun i _ => ⟨i,rfl⟩)
  intro h l
  obtain ⟨w,hw,_⟩ := empty h l
  obtain ⟨v,hv,ev,alive⟩ := seed hw A 0
  refine ⟨v,hv,fun p hp => ?_⟩
  obtain ⟨i,hi,rfl⟩ := names p hp
  change a.dispatch v ⟪a.tags.decl,i⟫
  simp only [Backend.dispatch,pi₁_pair,ite_true,declare,pi₂_pair,ev,hA i (lt_succ_iff_le.mpr hi)]
  exact alive i hi

end GroundCode

namespace Backend
variable {n u : M} (a : Backend n) (Q : Requests M)

/-- A numerical answer in the actual selected language, without
any assumed model presentation. Even c can be nonstandard. -/
theorem select (hs : a.trials.Open u) {k : ℕ} (pos : Bool) (c b : M) (ρ : Fin k → M)
    (hb : a.bot Q u b) (hρ : ∀ j, a.bot Q u (ρ j)) :
    ∃ i, a.bot Q u i ∧ ((program a.tags Q).plan a.trials).Supports u (fun w =>
      pick pos c (value w b) (matrixToVec (value w ∘ ρ)) (value w i)) :=
  (a.request Q u pos c b ρ hb hρ).select hs

open Cardinals.Omega
open scoped Cardinals.Triples.Internal
variable {D : Names M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {s : D.Presents R V}

theorem searches (d : s.BottomTests ((program a.tags Q).plan a.trials) u)
    (names : d.bot = a.bot Q u) (ev : d.value = value) {k : ℕ} (p : ArithmeticSemisentence k) :
    d.Searches p := by
  intro m sign φ _ b ρ hb hρ
  rw [names] at hb hρ
  rw [names,ev]
  exact ⟨a.request Q u sign ⌜φ⌝ b ρ hb hρ⟩

theorem downward (hs : a.trials.Open u)
    (d : s.BottomTests ((program a.tags Q).plan a.trials) u)
    (names : d.bot = a.bot Q u) (ev : d.value = value) (arith : d.Arithmetic)
    {A : Logic ℒₛₑₜ M} (aa : D.Reads A R) (φ : Reflection.Predicate) (i : M) :
    Holds φ (s.image aa i) → Holds φ i :=
  arith.downward hs aa (a.searches Q d names ev _) i

def localArithmetic (d : s.BottomTests ((program a.tags Q).plan a.trials) ∅)
    (names : d.bot = a.bot Q ∅) (ev : d.value = value) (o : d.Ordered)
    (add : d.Recorded (· + ·)) (mul : d.Recorded (· * ·)) :
    LocalArithmetic (program a.tags Q) a.trials s :=
  ⟨d,o,add,mul,a.searches Q d names ev _⟩

end Backend
end Bounded.Store

end Cardinals.Triples.Selection
end
