module

public import Cardinals.Triples.StageSupportTransfer
public import Cardinals.Triples.ConstructStage

/-! Descend through the definable inner class. The two inductions take
place in the outer set model, using a fixed relativized formula. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.StageSupport
open Iteration Construct OrdinalRun
set_option maxHeartbeats 4000000

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

abbrev Full := Tower (V := V) strongThroughDef allSets

def Rich (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] :=
  ∀ n : V, IsOrdinal n → ∀ a : V, IsOrdinal a →
    ∃ k : V, a ∈ k ∧ Success Full (fun _ => True) n k

variable {C : V → Prop}

def inside (C : V → Prop) (u n x a : V) : Prop :=
  Sat C (Rewriting.emb (towerDef strongThroughDef allSets)) ![n,x,a] (fun _ => u)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem inside_def (dc : ℒₛₑₜ-predicate C) (u : V) :
    ℒₛₑₜ-relation₃ (inside C u) := by
  apply sat_def_vec (m := 3) dc (Rewriting.emb (towerDef strongThroughDef allSets))
    (fun v => ![v 0,v 1,v 2]) (fun _ => u)
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by decide +revert
  rcases hi with rfl | rfl | rfl
  · exact Language.DefinableFunction.projection 0
  · exact Language.DefinableFunction.projection 1
  exact Language.DefinableFunction.projection 2

variable [Nonempty (World C)] [(World C)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem inside_iff (u n x a : World C) :
    inside C u.val n.val x.val a.val ↔ Full n x a := by
  have h := eval_iff_sat (Rewriting.emb (towerDef strongThroughDef allSets)) ![n,x,a] (fun _ => u)
  have e : (fun i => (![n,x,a] i).val) = ![n.val,x.val,a.val] := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by decide +revert
    rcases hi with rfl | rfl | rfl <;> rfl
  rw [e,Semiformula.eval_emb] at h
  exact h.symm.trans (tower_iff _ _ _ _ _)

variable (c : InnerClub C) (dc : ℒₛₑₜ-predicate C)
  {L : Twins.ClassOrder V} (cert : ∀ x : V, C x → L.Certified x)
include c dc cert in
theorem descend (n k : World C) (on' : IsOrdinal n)
    (hit : Certified L n.val k.val k.val) : Full n k k := by
  let Q := fun l d : V => ∀ x : V, C x → (d = x ∨ d ∈ x) →
    Certified L l x d → inside C k.val l x d
  have di := inside_def dc k.val
  have all : ∀ l : V, IsOrdinal l → ∀ d : V, IsOrdinal d → Q l d := by
    apply ordinal_induction (fun l => ∀ d : V, IsOrdinal d → Q l d)
      (by unfold Q Certified; definability)
    intro l ol lower
    apply ordinal_induction (Q l) (by unfold Q Certified; definability)
    intro d od ih x cx dx t
    let m : World C := ⟨l,c.ord l ol⟩
    let a : World C := ⟨d,c.ord d od⟩
    let u : World C := ⟨x,cx⟩
    obtain ⟨g,prev,step⟩ := split _ _ t
    have good := (L.through_iff _ _).mp g
    have ox := (c.inaccessible_of_through cert (κ := u) good).1
    have om := (c.ordinal_iff m).mp ol
    apply (inside_iff k m u a).mpr
    have au : a ∈ succ u := by
      apply mem_succ_iff.mpr
      rcases dx with e | lt
      · exact .inl (Subtype.ext e)
      exact .inr lt
    apply assemble _ _ au (strongThrough_iff _ _ |>.mpr (c.strongDiagonal dc cert good))
    · intro b hb
      exact (inside_iff k b u u).mp (lower b.val hb x ((c.ordinal_iff u).mpr ox)
        x cx (.inl rfl) (prev _ hb))
    intro b hb D _ club
    obtain ⟨y,hy,byy,next⟩ := step b.val hb D.val (cert _ D.property) ((c.club_iff u D).mpr club)
    obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hy
    exact ⟨z,hz,byy,(inside_iff k m z b).mp (ih b.val hb z.val z.property (.inr byy) next)⟩
  have ok := c.inaccessible_of_through cert (κ := k) ((L.through_iff _ _).mp (split _ _ hit).1)
  exact (inside_iff k n k k).mp (all n.val ((c.ordinal_iff n).mpr on') k.val
    ((c.ordinal_iff k).mpr ok.1) k.val k.property (.inl rfl) hit)

include c dc in
theorem rich_of_assertion {σ : SetTheorySemisentence 2} (h : Functional V σ)
    (values : ∀ x : V, C x → ∃ b : V, At σ b x)
    (ok : V↓[ℒₛₑₜ] ⊧ assertion σ) : Rich (World C) := by
  intro n on' a oa
  have cert (x : V) (hx : C x) := (h.certified_iff _).mpr (values _ hx)
  obtain ⟨k,ak,hit,unb,diag⟩ := (above_iff h _ _).mp ((assertion_iff _).mp ok a.val n.val)
    ((c.ordinal_iff n).mpr on') ((c.ordinal_iff a).mpr oa)
  obtain ⟨R,p,s⟩ := (h.sequenceOrder.order.through_iff _ _).mp (split _ _ hit).1
  let u : World C := ⟨k,c.ord _ (s _ _ p).1.1⟩
  refine ⟨u,ak,descend c dc cert n u on' hit,?_,?_⟩
  · intro b hb
    obtain ⟨y,hy,byy,t⟩ := unb b.val hb
    obtain ⟨z,hz,rfl⟩ := c.mem_val.mp (show y ∈ u.val from hy)
    exact ⟨z,hz,byy,descend c dc cert n z on' t⟩
  intro D _ club b hb
  obtain ⟨y,hy,byy,t⟩ := diag D.val (cert _ D.property) ((c.club_iff _ _).mpr club) b.val hb
  obtain ⟨z,hz,rfl⟩ := c.mem_val.mp hy
  exact ⟨z,hz,byy,descend c dc cert n z on' t⟩

theorem inner_rich (W : Type) [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    [(Inner W)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖] (ok : W↓[ℒₛₑₜ] ⊧ assertion enumeration) : Rich (Inner W) :=
  rich_of_assertion (adequate W).toClosedList.innerClub (Catalogue.listed_def _)
    (Catalogue.functional (deterministic operations)) (fun _ hx => hx) ok

end Cardinals.Triples.StageSupport
end
