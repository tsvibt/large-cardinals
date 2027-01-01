module

public import Cardinals.Triples.LabelGround
public import Cardinals.Triples.LabelRollback
public import Cardinals.Triples.LabelPresent

/-!
# Exact bottom domain

Every present number of the trial determines a unique bottom label,
with all the array and field checks in force. An arbitrary extra
filter can govern positive cells. It has no bearing on this result.
-/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace Cardinals.Triples.Code.Internal.LabelsPA
open Language IsMapping
open Cardinals.Triples.Selection

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]


namespace Ground

variable {w x a n : V} (t : Valid false (graph w) (unit w) (carrier w))
    {b : Labels (carrier w)} (hb : b.val = base w) (H B : V) (d : Filter V)

instance numeral_def : ℒₒᵣ-function₂[V] numeral := by
  have : ℒₒᵣ-function₂[V] insert := FFL.FirstOrder.Defined.to_definable ⟨insert_defined.df⟩
  unfold numeral
  rw [show (fun (w n : V) => ({⟪(1 : V),(0 : V)⟫,⟪(4 : V),base w⟫,⟪(5 : V),n⟫} : V)) =
      (fun w n => insert ⟪(1 : V),(0 : V)⟫ (insert ⟪(4 : V),base w⟫
        (insert ⟪(5 : V),n⟫ (∅ : V)))) by
    funext w n
    rw [singleton_eq_insert]]
  apply DefinableFunction₂.comp (F := insert)
  · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  apply DefinableFunction₂.comp (F := insert)
  · apply DefinableFunction₂.comp (F := pair)
    · infer_instance
    apply DefinableFunction₁.comp (F := base); infer_instance
  apply DefinableFunction₂.comp (F := insert)
  · apply DefinableFunction₂.comp (F := pair) <;> infer_instance
  infer_instance

def policy : Filter V where
  test W S x a :=
    (π₁ a = base W → (∃ n, Present t H B x n ∧ data a = numeral W n) ∧
      ∀ f y, Live W f x y → present (jump W f x y a) = present a) ∧
    ((¬π₁ a = base W) → leq W (base W) (π₁ a) ∧ d.test W S x a)
  arith := by
    have := d.arith
    apply Definable.and
    · apply Definable.imp
      · apply DefinableRel.comp (P := Eq)
        · apply DefinableFunction₁.comp (F := pi₁); infer_instance
        apply DefinableFunction₁.comp (F := base); infer_instance
      apply Definable.and
      · apply Definable.exs
        apply Definable.and
        · apply DefinableRel₃.comp (P := Present t H) <;> infer_instance
        apply DefinableRel.comp (P := Eq)
        · apply DefinableFunction₁.comp (F := data); infer_instance
        apply DefinableFunction₂.comp (F := numeral) <;> infer_instance
      apply Definable.all
      apply Definable.all
      apply Definable.imp
      · apply DefinableRel₄.comp (P := Live) <;> infer_instance
      apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₁.comp (F := present)
        apply DefinableFunction₅.comp (F := jump) <;> infer_instance
      apply DefinableFunction₁.comp (F := present); infer_instance
    apply Definable.imp
    · apply Definable.not
      apply DefinableRel.comp (P := Eq)
      · apply DefinableFunction₁.comp (F := pi₁); infer_instance
      apply DefinableFunction₁.comp (F := base); infer_instance
    apply Definable.and
    · apply DefinableRel₃.comp (P := leq)
      · infer_instance
      · apply DefinableFunction₁.comp (F := base); infer_instance
      apply DefinableFunction₁.comp (F := pi₁); infer_instance
    apply DefinableRel₄.comp (P := d.test) <;> infer_instance

def pool := (policy t H B d).restricted.ordered.signed.checked

def CodeAt (x n a : V) := (pool t H B d).valid w x a ∧ π₁ a = base w ∧ fieldAt a 5 = n

theorem extract (u : CodeAt t H B d x n a) :
    Present t H B x n ∧ data a = numeral w n ∧
    ∀ f y, Live w f x y → present (jump w f x y a) = present a := by
  have test : (policy t H B d).test w ((pool t H B d).prior w x a) x a :=
    ((pool t H B d).fields t u.1).2.2.2.2.2
  obtain ⟨⟨m,p,e⟩,same⟩ := test.1 u.2.1
  have eq := (decode e).2.2.symm.trans u.2.2
  exact ⟨eq ▸ p,eq ▸ e,same⟩

include hb in
theorem unique (u : CodeAt t H B d x n a) {c : V} (v : CodeAt t H B d x n c) : a = c := by
  obtain ⟨_,e,s⟩ := extract t H B d u
  obtain ⟨_,e',s'⟩ := extract t H B d v
  have now : present a = present c := by rw [present,present,u.2.1,v.2.1,e,e']
  exact (pool t H B d).extensional t hb u.1 v.1
    ⟨now,fun f y l => (s f y l).trans (now.trans (s' f y l).symm)⟩

include hb in
theorem number (hx : x ∈ carrier w) (p : Present t H B x n) :
    ∃ a, CodeAt t H B d x n a := by
  have ar : ℒₒᵣ-predicate[V] (fun z => Present t H B z n) := by
    apply DefinableRel₃.comp (P := Present t H) <;> infer_instance
  have baseMem : base w ∈ carrier w := hb ▸ b.property
  have pay := payload baseMem (present_bound t p hx)
  have mono : ∀ x y, x ∈ carrier w → y ∈ carrier w → leq w x y →
      Present t H B x n → Present t H B y n :=
    fun x y ix iy le h => Present.mono (y := ⟨x,ix⟩) (y' := ⟨y,iy⟩) h
      ((t.rep.le ⟨x,ix⟩ ⟨y,iy⟩).mp le)
  have extra : ∀ z S c, z ∈ carrier w → Present t H B z n → π₁ c = base w →
      data c = numeral w n →
      (∀ f y, Live w f z y → π₁ (jump w f z y c) = base w ∧ data (jump w f z y c) = numeral w n) →
      (policy t H B d).restricted.test w S z c := by
    intro z S c _ pres eq obs same
    refine ⟨fun ne => (ne eq).elim,fun _ => ⟨⟨n,pres,obs⟩,?_⟩,fun ne => (ne eq).elim⟩
    intro f y l
    rw [present,present,(same f y l).1,(same f y l).2,eq,obs]
  obtain ⟨a,va,top,obs,_⟩ := admit t hb ar (policy t H B d).restricted pay mono extra hx p
  exact ⟨a,va,top,(decode obs).2.2⟩

include hb in
theorem exact_domain (hx : x ∈ carrier w) :
    Present t H B x n ↔ ∃! a, CodeAt t H B d x n a := by
  constructor
  · intro p
    obtain ⟨a,u⟩ := number t hb H B d hx p
    exact ⟨a,u,fun _ v => unique t hb H B d v u⟩
  rintro ⟨a,u,_⟩
  exact (extract t H B d u).1

include hb in
theorem push_number {X Y : Labels (carrier w)} (f : Action t b)
    (u : CodeAt t H B d X n a) (le : t.table.le (f.fn X) Y) (vy : Y ≠ t.table.e) :
    CodeAt t H B d Y n (((pool t H B d).system t hb).push f X Y a) := by
  have e := (extract t H B d u).2.2 _ _ (live_of hb f le vy)
  have top := congrArg pi₁ e
  have obs := congrArg pi₂ e
  simp only [present,pi₁_pair,pi₂_pair] at top obs
  exact ⟨((pool t H B d).system t hb).push_valid f (x := X) (y := Y) (a := a) u.1 le vy,
    top.trans u.2.1,(decode (obs.trans (extract t H B d u).2.1)).2.2⟩

end Ground

end Cardinals.Triples.Code.Internal.LabelsPA
end
