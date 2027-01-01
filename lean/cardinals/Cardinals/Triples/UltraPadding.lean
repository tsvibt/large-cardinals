module

public import Cardinals.Triples.UltraRanks
public import Cardinals.Triples.WindowExtraction

/-!
# One new row and pointwise padding suffice

The old entries can be copied simultaneously even when their number is
nonstandard. The inverse seed enumeration recovers their values from the
diagonal image of the old graph. Use choice in the target for the labels,
so padding needs no externally chosen sequence and no uniqueness of rows.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples
open WindowInduction

namespace Huge
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
  {k l d U n v w : V}

def ReadsAt (Row : SetTheorySemisentence 6) (d v i x : V) : Prop :=
  V ⊧/![d,x,v ‘ i,v ‘ (succ i),v ‘ (succ (succ i)),v ‘ (succ (succ (succ i)))] Row

instance readsAt_defined (Row : SetTheorySemisentence 6) :
    ℒₛₑₜ-relation₄[V] (ReadsAt Row) via
    “d v i x. ∃ j k l, !isSucc j i ∧ !isSucc k j ∧ !isSucc l k ∧
      ∃ a b c t, !value.dfn a v i ∧ !value.dfn b v j ∧
        !value.dfn c v k ∧ !value.dfn t v l ∧ !Row d x a b c t” :=
  ⟨fun _ => by simp [ReadsAt]⟩

theorem choose_rows {Row : SetTheorySemisentence 6}
    (point : ∀ i ∈ n, ∃ x, ReadsAt Row d v i x) :
    ∃ w, IsFunction w ∧ domain w = n ∧ ∀ i ∈ n, At Row d w v i := by
  obtain ⟨_,f,hf,ok⟩ := internal_choice n (ReadsAt Row d v)
    (by have := (readsAt_defined (V := V) Row).to_definable; definability)
  exact ⟨f,IsFunction.of_mem hf,domain_eq_of_mem_function hf,fun i hi => ok _ hi (point i hi)⟩

namespace Witness
variable (H : Witness k l d U)

def Pads (Row : SetTheorySemisentence 6) (p : H.ultra.Model) : Prop :=
  ∀ x a b c t : V, a ∈ succ d → b ∈ succ d → c ∈ succ d → t ∈ succ d →
    (V ⊧/![d,x,a,b,c,t] Row) →
    ∃ y, H.ultra.Model ⊧/![H.ultra.j d,y,p ‘ (H.ultra.j a),p ‘ (H.ultra.j b),
      p ‘ (H.ultra.j c),p ‘ (H.ultra.j t)] Row

def NewRow (Row : SetTheorySemisentence 6) : Prop :=
  ∃ z, H.ultra.Model ⊧/![H.ultra.j d,z,H.ultra.seed ∩ H.ultra.j k,
    H.ultra.j k,H.ultra.j l,H.ultra.j d] Row

include H

theorem old_indices (hn : n ∈ (ω : V)) (x : H.ultra.Model) (hx : x ∈ H.ultra.j n) :
    ∃ i ∈ n, H.ultra.j i = x :=
  (H.critical.1 n (H.first.1.transitive _ H.first.2.1 _ hn) x).mp hx

theorem lift_levels {p : H.ultra.Model} (q : H.Placement p)
    (hn : n ∈ (ω : V)) (hv : v ∈ (succ d) ^ n) :
    ∃ v' ∈ (H.ultra.j d) ^ (H.ultra.j n),
      ∀ i ∈ n, v' ‘ (H.ultra.j i) = p ‘ (H.ultra.j (v ‘ i)) := by
  let h := H.ultra
  let R (x y : h.Model) := y = p ‘ ((h.j v) ‘ x)
  have tot (x : h.Model) (hx : x ∈ h.j n) : ∃ y ∈ h.j d, R x y := by
    obtain ⟨i,hi,rfl⟩ := H.old_indices hn x hx
    exact ⟨_,q.into _ (Positive.at_argument hv hi).2,by unfold R; rw [h.j_eval]⟩
  obtain ⟨v',vf,vr⟩ := bounded_choice (h.j n) (h.j d) R (by unfold R; definability) tot
  refine ⟨v',vf,fun i hi => ?_⟩
  have e := vr _ ((h.elementary.mem_iff _ _).mp hi)
  unfold R at e
  rw [h.j_eval] at e
  exact e

theorem pad_graphs {Row : SetTheorySemisentence 6} {p : H.ultra.Model}
    (q : H.Placement p) (pad : H.Pads Row p) (hn : n ∈ (ω : V))
    (g : Graphs Row n k l d v w) :
    ∃ v' w', Prefix Row (H.ultra.j n) (H.ultra.seed ∩ H.ultra.j k)
      (H.ultra.j k) (H.ultra.j l) (H.ultra.j d) v' w' := by
  let h := H.ultra
  have hj := h.elementary
  have on := IsOrdinal.nat hn
  let m := succ (succ (succ n))
  have om : IsOrdinal m := IsOrdinal.succ
  have hm : m ∈ (ω : V) := ω_succ_closed (ω_succ_closed (ω_succ_closed hn))
  have a0 : n ∈ m := mem_subset_refl _ _ (mem_subset_refl _ _ (mem_succ_self _))
  have a1 : succ n ∈ m := mem_subset_refl _ _ (mem_succ_self _)
  have a2 : succ (succ n) ∈ m := mem_succ_self _
  obtain ⟨hv,_,_,strict,e₀,e₁,e₂,row⟩ := g
  obtain ⟨v',vf,copy⟩ := H.lift_levels q hm hv
  have jm : h.j m = succ (succ (succ (h.j n))) := by simp only [m,hj.succ_map]
  have each (x : h.Model) (hx : x ∈ h.j n) : ∃ z, ReadsAt Row (h.j d) v' x z := by
    obtain ⟨i,hi,rfl⟩ := H.old_indices hn x hx
    have j := next_mem hi
    have t := next_mem j
    have u := next_mem t
    obtain ⟨z,hz⟩ := pad _ _ _ _ _
      (Positive.at_argument hv (om.transitive _ a0 _ hi)).2
      (Positive.at_argument hv (om.transitive _ a1 _ j)).2
      (Positive.at_argument hv (om.transitive _ a2 _ t)).2
      (Positive.at_argument hv u).2 (row _ hi)
    refine ⟨z,?_⟩
    unfold ReadsAt
    rw [← hj.succ_map,← hj.succ_map,← hj.succ_map,copy _ (om.transitive _ a0 _ hi),
      copy _ (om.transitive _ a1 _ j),copy _ (om.transitive _ a2 _ t),copy _ u]
    exact hz
  obtain ⟨w',wf,wd,rows⟩ := choose_rows each
  refine ⟨v',w',?_,wf,wd,?_,?_,?_,?_,rows⟩
  · rw [← jm]
    exact vf
  · rw [← jm]
    intro x hx y hy xy
    obtain ⟨i,hi,rfl⟩ := H.old_indices hm x hx
    obtain ⟨j,hj',rfl⟩ := H.old_indices hm y hy
    rw [copy i hi,copy j hj']
    exact q.strict _ (Positive.at_argument hv hi).2 _ (Positive.at_argument hv hj').2
      (strict i hi j hj' ((hj.mem_iff _ _).mpr xy))
  · rw [copy n a0,e₀,q.first]
  · rw [← hj.succ_map,copy _ a1,e₁,q.middle]
  · rw [← hj.succ_map,← hj.succ_map,copy _ a2,e₂,q.last]

/-- U3 after the two pointwise row constructions in U2. -/
theorem windows {Row : SetTheorySemisentence 6}
    (pad : ∀ p, H.Placement p → H.Pads Row p) (new : H.NewRow Row) :
    ∀ n ∈ (ω : V), ∃ v w, Graphs Row n k l d v w := by
  obtain ⟨p,q⟩ := H.placement
  obtain ⟨z,nr⟩ := new
  exact of_padding H.ultra.elementary Row H.last.1 H.step₁ H.step₂ nr
    (fun _ hn _ _ g => H.pad_graphs q (pad p q) hn g)

end Witness
end Huge

namespace Internal
open Omega

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]

/-- The filtration and its first-move laws are independent of the request
size. The defining formula for a trajectory has no free parameters. -/
structure Hierarchy (Row : SetTheorySemisentence 6) (d : V) where
  I : V
  E : V
  M : V
  e : V
  u : V
  c : V
  member : u ∈ I
  family : Family I E M e
  moves : Moves (E ‘ u) e (M ‘ u) c
  reads : ReadsRow Row d moves

theorem upper_of_rows (Row : SetTheorySemisentence 6)
    (build : ∀ (B : Type) [SetStructure B] [Nonempty B] [B↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖],
      ∀ k l d U : B, ∀ H : Huge.Witness k l d U, Nonempty (Hierarchy Row d) ∧
        (∀ p, H.Placement p → H.Pads Row p) ∧ H.NewRow Row) :
    twoHuge ⊢ translation.translate F := by
  apply upper_of_listed
  intro B _ _ _ k l d U H n
  obtain ⟨⟨f⟩,pad,new⟩ := build B k l d U H
  obtain ⟨v,w,h⟩ := H.windows pad new n.val (nat n)
  exact f.family.extract f.member f.moves f.reads h

end Internal
end Cardinals.Triples
end

