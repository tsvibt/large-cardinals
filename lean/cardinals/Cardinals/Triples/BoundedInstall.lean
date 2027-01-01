module

public import Cardinals.Triples.BoundedGround
public import Cardinals.Triples.BoundedReadback

/-!
# Discharging the bounded search decoder on ground trials

Any old condition containing the declarations fixes an index
larger than all input names. The extension changes only the
numerical array. Even the two resource bounds stay unchanged.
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
variable {Q : Requests M} {n u : M} {test : M → M → Prop} {dt : ℒₒᵣ-relation test}
    {bot : M → Prop} {k : ℕ} {ρ : Fin k → M} {pos : Bool} {c b : M}
    {a : LanguageSpec Q n test dt u bot}

def Form.request (r : Form a pos c b ρ) (hb : bot b) (hρ : ∀ j, bot (ρ j)) :
    Request Q (Ground.trials n test dt) u bot value pos c b ρ where
  key := r.key
  ready := r.ready hb hρ
  read := by
    intro i _
    refine ⟨i,fun selected => (a.bottom i).mpr (selected _ ?_),0,0,?_⟩
    · rw [r.package]
      simp
    intro w _ _ fit
    exact ((r.package_iff w i).mp fit).2
  write := by
    intro g inc
    obtain ⟨late,all⟩ := r.fresh inc
    refine ⟨g,r.eligible g,fun h l => ⟨h,l,?_⟩⟩
    intro w room good
    have live (i : M) (m : ⟪a.decl,i⟫ ∈ Q.need ⟪1,r.key⟫) :
        a.live (core w) (value w i) := by
      simpa only [declare,pi₂_pair] using (a.declaration w i).mp (good _ (inc _ m))
    have bound := live b ((r.need _).mpr (.inl rfl))
    obtain ⟨f,hf⟩ := a.frame w
      ((Ground.trials n test dt).shrink zero_le zero_le room) _ bound
    refine ⟨f,(hf _).mp bound,
      fun j => (hf _).mp (live _ ((r.need _).mpr (.inr ⟨j,rfl⟩))),?_⟩
    intro i hi
    obtain ⟨v,cap,old,eq,small,new⟩ := preserve a.locality room good le_rfl i
    refine ⟨v,cap,old,fun fires => (r.package_iff v g).mpr ?_⟩
    have same : value v ∘ ρ = value w ∘ ρ := funext fun j => small _ (all j)
    rw [← eq,small _ late,new,same]
    exact ⟨(hf i).mpr hi,fires.2⟩

open Cardinals.Omega
open scoped Cardinals.Triples.Internal

/-- The only remaining per-formula data are the syntax of the requests.
The sign of every search is determined by the binder being treated. -/
theorem prepare {D : Names M} {R : M → M → M → Prop}
    {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
    {s : D.Presents R V} (d : s.BottomTests (Q.plan (Ground.trials n test dt)) u)
    (lang : LanguageSpec Q n test dt u d.bot) (ev : d.value = value)
    {p : ArithmeticSemisentence k}
    (forms : ∀ {m : ℕ} {sign : Bool} {φ : ArithmeticSemisentence (m+1)}, Needs sign φ p →
      ∀ b (ρ : Fin m → M), d.bot b → (∀ j, d.bot (ρ j)) →
        Nonempty (Form lang sign ⌜φ⌝ b ρ)) : d.Searches p := by
  intro m sign φ o b ρ hb hρ
  obtain ⟨r⟩ := forms o b ρ hb hρ
  rw [ev]
  exact ⟨r.request hb hρ⟩

end Bounded.Store

end Cardinals.Triples.Selection
end
