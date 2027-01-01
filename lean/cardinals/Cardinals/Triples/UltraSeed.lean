module

public import Cardinals.Triples.Ultrapower

/-! The order-two seed calculation in the uncollapsed ultrapower.
Since the model may be ill-founded externally, ordinals in the source
and target are compared by order isomorphisms, not by identifying their
underlying types. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples.Huge

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖]
    {I U k l n b : V}

namespace Ultra
variable (h : Ultra I U)
include h

theorem mk_eq_j (f : Graph I) (a : V) :
    h.mk f = h.j a ↔ Large U (fun i => f.read i = a) := by
  rw [j,h.mk_eq]
  constructor <;> rintro ⟨D,hD,p⟩ <;> refine ⟨D,hD,fun i hi => ?_⟩
  · exact (p i hi).trans (Graph.read_const a i ((h.2.1 D hD).1 i hi))
  · exact (p i hi).trans (Graph.read_const a i ((h.2.1 D hD).1 i hi)).symm

theorem mk_mem_j (f : Graph I) (a : V) :
    h.mk f ∈ h.j a ↔ Large U (fun i => f.read i ∈ a) := by
  rw [j,h.mk_mem]
  constructor <;> rintro ⟨D,hD,p⟩ <;> refine ⟨D,hD,fun i hi => ?_⟩
  · simpa only [Graph.read_const a i ((h.2.1 D hD).1 i hi)] using p i hi
  · dsimp only
    rw [Graph.read_const a i ((h.2.1 D hD).1 i hi)]
    exact p i hi

/-- Below k the embedding has no new predecessors. No ambient well-order
of the model's ordinals is required. -/
theorem small (comp : CompleteAt I U k) (hb : b ∈ k) (x : h.Model) :
    x ∈ h.j b ↔ ∃ a ∈ b, h.j a = x := by
  refine ⟨?_,by rintro ⟨a,ha,rfl⟩; exact (h.elementary.mem_iff _ _).mp ha⟩
  obtain ⟨f,rfl⟩ := h.surj x
  intro hx
  obtain ⟨D,hD,good⟩ := (h.mk_mem_j f b).mp hx
  by_contra fail
  have bad : ¬∃ i ∈ b, ∃ E ∈ U, ∀ x ∈ E, f.code ‘ x = i := by
    rintro ⟨i,hi,c⟩
    exact fail ⟨i,hi,((h.mk_eq_j f i).mpr c).symm⟩
  obtain ⟨g,hg,out⟩ := h.avoid _ _ bad
  obtain ⟨C,hC,closed⟩ := comp b hb g hg
  obtain ⟨i,hi⟩ := h.pick (h.meet hD hC)
  obtain ⟨hd,hc⟩ := mem_inter_iff.mp hi
  exact out _ (good i hd) i (((closed i).mp hc).2 _ (good i hd)) rfl

def seed : h.Model := h.mk (Graph.ofDef I (fun i => i) (by definability))

theorem mk_mem_seed (f : Graph I) :
    h.mk f ∈ h.seed ↔ Large U (fun i => f.read i ∈ i) := by
  rw [seed,h.mk_mem]
  constructor <;> rintro ⟨D,hD,p⟩ <;> refine ⟨D,hD,fun i hi => ?_⟩
  · simpa only [Graph.read_ofDef _ _ i ((h.2.1 D hD).1 i hi)] using p i hi
  · dsimp only
    rw [Graph.read_ofDef _ _ i ((h.2.1 D hD).1 i hi)]
    exact p i hi

/-- Transfer a formula with a representative in its first slot and diagonal
parameters in the remaining slots. -/
theorem at_point (f : Graph I) {m : ℕ} (φ : SetTheorySemisentence (m+1)) (e : Fin m → V) :
    (h.Model ⊧/(h.mk f :> h.j ∘ e) φ) ↔ Large U (fun i => V ⊧/(f.read i :> e) φ) := by
  let g := f :> Graph.const I ∘ e
  have map : h.mk ∘ g = (h.mk f :> h.j ∘ e) := Matrix.comp_vecCons h.mk f _
  have eq (i : V) (hi : i ∈ I) : (fun r => (g r).read i) = (f.read i :> e) := by
    change (fun r => ((f :> Graph.const I ∘ e) r).read i) = _
    rw [Graph.read_cons]
    exact congrArg (Matrix.vecCons (f.read i)) (funext fun r => Graph.read_const (e r) _ hi)
  rw [← map,h.los]
  constructor <;> rintro ⟨D,hD,p⟩ <;> refine ⟨D,hD,fun i hi => ?_⟩
  · dsimp only
    rw [← eq i ((h.2.1 D hD).1 i hi)]
    exact p i hi
  · dsimp only
    rw [eq i ((h.2.1 D hD).1 i hi)]
    exact p i hi

theorem at_seed {m : ℕ} (φ : SetTheorySemisentence (m+1)) (e : Fin m → V) :
    (h.Model ⊧/(h.seed :> h.j ∘ e) φ) ↔ Large U (fun i => V ⊧/(i :> e) φ) := by
  rw [seed,h.at_point]
  constructor <;> rintro ⟨D,hD,p⟩ <;> refine ⟨D,hD,fun i hi => ?_⟩ <;>
    simpa only [Graph.read_ofDef _ _ _ ((h.2.1 D hD).1 i hi)] using p i hi

/-- A predicate on diagonal arguments may use a fixed target parameter.
Łoś makes this predicate definable in the source. -/
theorem fixed_def (f : h.Model) : ℒₛₑₜ-predicate (fun a => f ‘ (h.j a) = h.j a) := by
  obtain ⟨g,rfl⟩ := h.surj f
  let P (a : V) := ∃ D ∈ U, ∀ i ∈ D, (g.read i) ‘ a = a
  have d : ℒₛₑₜ-predicate P := by unfold P; definability
  refine Language.DefinablePred.of_iff d (fun a => ?_)
  have l := h.at_point g (f“f a. !value.dfn f a = a”) ![a]
  simpa [Function.comp_def, Large, P] using l

end Ultra

namespace Witness
variable (W : Witness k l n U)
include W

/-- Fineness and normality identify the seed with the complete pointwise
image of n. -/
theorem seed_iff (x : W.ultra.Model) :
    x ∈ W.ultra.seed ↔ ∃ a ∈ n, W.ultra.j a = x := by
  constructor
  · obtain ⟨f,rfl⟩ := W.ultra.surj x
    intro hx
    obtain ⟨D,hD,reg⟩ := (W.ultra.mk_mem_seed f).mp hx
    obtain ⟨a,ha,E,hE,_,constant⟩ :=
      W.ultra.regressive (f := f.code) W.normal hD reg
    exact ⟨a,ha,((W.ultra.mk_eq_j f a).mpr ⟨E,hE,constant⟩).symm⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨D,hD,good⟩ := W.fine a ha
    apply (W.ultra.mk_mem_seed (Graph.const _ a)).mpr
    refine ⟨D,hD,fun i hi => ?_⟩
    obtain ⟨hI,mem⟩ := (good i).mp hi
    rw [Graph.read_const _ _ hI]
    exact mem

theorem trace_iff (hb : b ⊆ n) (x : W.ultra.Model) :
    x ∈ W.ultra.seed ∩ W.ultra.j b ↔ ∃ a ∈ b, W.ultra.j a = x := by
  rw [mem_inter_iff,W.seed_iff]
  constructor
  · rintro ⟨⟨a,_,rfl⟩,m⟩
    exact ⟨a,(W.ultra.elementary.mem_iff _ _).mpr m,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,hb a ha,rfl⟩,(W.ultra.elementary.mem_iff _ _).mp ha⟩

/-- The two support conditions at the seed, computed in the target. -/
theorem seed_types :
    OrderType (W.ultra.seed ∩ W.ultra.j l) (W.ultra.j k) ∧
    OrderType W.ultra.seed (W.ultra.j l) := by
  let φ : SetTheorySemisentence 3 :=
    f“X k l. !OrderType.dfn (!inter.dfn X l) k ∧ !OrderType.dfn X l”
  obtain ⟨D,hD,s⟩ := W.support
  have p : W.ultra.Model ⊧/(W.ultra.seed :> W.ultra.j ∘ ![k,l]) φ := by
    apply (W.ultra.at_seed φ ![k,l]).mpr
    refine ⟨D,hD,fun i hi => ?_⟩
    simpa [φ] using ((s i).mp hi).2
  simpa [φ,Function.comp_def] using p


theorem middle_sub : l ⊆ n := W.last.1.toIsTransitive.transitive _ W.step₂

theorem first_sub : k ⊆ l := W.middle.1.toIsTransitive.transitive _ W.step₁

end Witness

theorem Bij.onto {f X Y y : V} (b : Bij f X Y) (hy : y ∈ Y) :
    ∃ x ∈ X, f ‘ x = y := by
  obtain ⟨x,hx⟩ := mem_range_iff.mp (show y ∈ range f by rwa [b.2.2])
  refine ⟨x,?_,value_eq b.1 hx⟩
  rw [← domain_eq_of_mem_function b.1]
  exact mem_domain_of_kpair_mem hx

theorem Bij.into {f X Y x : V} (b : Bij f X Y) (hx : x ∈ X) : f ‘ x ∈ Y :=
  b.2.2 ▸ value_mem_range b.1 hx

namespace Ultra
variable (h : Ultra I U)

/-- A target ordinal B has the source order type b, witnessed by an
internal order isomorphism onto the pointwise image of b. -/
def Represents (b : V) (B : h.Model) : Prop :=
  IsOrdinal B ∧ ∃ S, OrderType S B ∧ ∀ x, x ∈ S ↔ ∃ a ∈ b, h.j a = x

end Ultra

namespace Witness
variable (W : Witness k l n U)
include W

/-- The first image cardinal has the order type of the middle cardinal. -/
theorem first_image : W.ultra.Represents l (W.ultra.j k) :=
  ⟨(W.ultra.elementary.ordinal_iff _).mp W.first.1,
    _,W.seed_types.1,W.trace_iff W.middle_sub⟩

/-- The second image cardinal has the order type of the last cardinal. -/
theorem middle_image : W.ultra.Represents n (W.ultra.j l) :=
  ⟨(W.ultra.elementary.ordinal_iff _).mp W.middle.1,
    _,W.seed_types.2,W.seed_iff⟩

/-- The enumeration of the first trace fixes the diagonal below k. The
induction predicate is definable in the source, so this also works for
nonstandard ordinals. -/
theorem enumeration_fixed {f : W.ultra.Model}
    (bij : Bij f (W.ultra.j k) (W.ultra.seed ∩ W.ultra.j l))
    (inc : ∀ x ∈ W.ultra.j k, ∀ y ∈ W.ultra.j k, (x ∈ y ↔ f ‘ x ∈ f ‘ y))
    (a : V) (ha : a ∈ k) : f ‘ (W.ultra.j a) = W.ultra.j a := by
  let h := W.ultra
  let P (a : V) := f ‘ (h.j a) = h.j a
  have d : ℒₛₑₜ-predicate P := h.fixed_def f
  refine set_induction (fun a => a ∈ k → P a) (by definability) ?_ a ha
  intro a ih ha
  have hja := (h.elementary.mem_iff _ _).mp ha
  obtain ⟨b,hb,eq⟩ := (W.trace_iff W.middle_sub _).mp (bij.into hja)
  suffices a = b from by subst b; exact eq.symm
  apply mem_ext_iff.mpr
  intro c
  constructor
  · intro hc
    have ck := W.first.1.toIsTransitive.mem_trans hc ha
    have cc := inc _ ((h.elementary.mem_iff _ _).mp ck) _ hja
    apply (h.elementary.mem_iff c b).mpr
    rw [eq, ← show f ‘ (h.j c) = h.j c from ih c hc ck]
    exact cc.mp ((h.elementary.mem_iff _ _).mp hc)
  · intro hc
    have cl := W.middle.1.toIsTransitive.mem_trans hc hb
    have js := (W.trace_iff W.middle_sub (h.j c)).mpr ⟨c,cl,rfl⟩
    obtain ⟨x,hx,fx⟩ := bij.onto js
    have xa := (inc _ hx _ hja).mpr (by
      rw [fx, ← eq]
      exact (h.elementary.mem_iff _ _).mp hc)
    obtain ⟨z,hz,rfl⟩ := (h.small W.complete ha x).mp xa
    have fix : f ‘ (h.j z) = h.j z := ih z hz (W.first.1.toIsTransitive.mem_trans hz ha)
    exact (h.elementary.injective (fix.symm.trans fx)) ▸ hz

/-- k is the first ordinal with a new predecessor. Its pointwise image
is itself the initial segment cut out by the seed. -/
theorem critical :
    (∀ b ∈ k, ∀ x, x ∈ W.ultra.j b ↔ ∃ a ∈ b, W.ultra.j a = x) ∧
    W.ultra.seed ∩ W.ultra.j k ∈ W.ultra.j k ∧
    (∀ x, x ∈ W.ultra.seed ∩ W.ultra.j k ↔ ∃ a ∈ k, W.ultra.j a = x) := by
  let h := W.ultra
  have sub := subset_trans W.first_sub W.middle_sub
  refine ⟨fun _ hb => h.small W.complete hb,?_,W.trace_iff sub⟩
  obtain ⟨f,bij,inc⟩ := W.seed_types.1
  have jk := (W.trace_iff W.middle_sub (h.j k)).mpr ⟨k,W.step₁,rfl⟩
  obtain ⟨x,hx,fx⟩ := bij.onto jk
  suffices h.seed ∩ h.j k = x from this.symm ▸ hx
  apply mem_ext_iff.mpr
  intro y
  rw [W.trace_iff sub]
  constructor
  · rintro ⟨a,ha,rfl⟩
    apply (inc _ ((h.elementary.mem_iff _ _).mp ha) _ hx).mpr
    rw [fx,W.enumeration_fixed bij inc a ha]
    exact (h.elementary.mem_iff _ _).mp ha
  · intro hy
    have yk := W.first_image.1.toIsTransitive.mem_trans hy hx
    obtain ⟨a,_,eq⟩ := (W.trace_iff W.middle_sub _).mp (bij.into yk)
    have ak : a ∈ k := (h.elementary.mem_iff _ _).mpr (by
      rw [eq, ← fx]
      exact (inc _ yk _ hx).mp hy)
    refine ⟨a,ak,?_⟩
    have e : f ‘ (h.j a) = f ‘ y := (W.enumeration_fixed bij inc a ak).trans eq
    have point (z : h.Model) (hz : z ∈ h.j k) : ⟨z,f ‘ z⟩ₖ ∈ f := by
      obtain ⟨v,_,hv⟩ := exists_of_mem_function bij.1 z hz
      rwa [value_eq bij.1 hv]
    exact bij.2.1 _ _ _ (e ▸ point _ ((h.elementary.mem_iff _ _).mp ak)) (point _ yk)

end Witness
end Cardinals.Triples.Huge
end
