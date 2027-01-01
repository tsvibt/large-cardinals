module

public import Cardinals.Triples.HigherCollect
public import Cardinals.Triples.HeightAmbient
public import Cardinals.Triples.ExtensionRelativize

/-! Absoluteness of formulas with quantifiers over iterated power sets. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

namespace Cardinals.Triples

set_option maxHeartbeats 3200000

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

namespace Higher
open CodedPair

def layer (x : V) : ℕ → V
  | 0 => x
  | m+1 => ℘ (layer x m)

/-- Supply the restriction of the quantifiers as an extra, final slot. -/
def over (R : SetTheorySemisentence 4) : ℕ → SetTheorySemisentence 5
  | 0 => within R
  | m+1 => “a p x y t. ∃ u, !power.dfn u t ∧ !(over R m) a p x y u”

def localTest (R : SetTheorySemisentence 4) (m : ℕ) : SetTheorySemisentence 4 :=
  “a p x y. !(over R m) a p x y a”

theorem over_iff (R : SetTheorySemisentence 4) (m : ℕ) (a p x y t : V) :
    (V ⊧/![a,p,x,y,t] (over R m)) ↔ (V ⊧/![a,p,x,y,layer t m] (within R)) := by
  have step (i : ℕ) (z : V) : layer (℘ z) i = layer z (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [layer,ih,← layer]
  induction m generalizing t with
  | zero => exact Iff.rfl
  | succ m ih => simpa [over,step] using ih (℘ t)

@[simp] theorem localTest_iff (R : SetTheorySemisentence 4) (m : ℕ) (a p x y : V) :
    (V ⊧/![a,p,x,y] (localTest R m)) ↔ (V ⊧/![a,p,x,y,layer a m] (within R)) := by
  simpa [localTest] using over_iff R m a p x y a

variable {U W : Type} [SetStructure U] [SetStructure W]
  {j : U → W} {i : W → V} {w : W} {D : V} (p : AmbientPair j i w D)
include p

/-- Quantifiers move by initiality. Atomic parameters may lie outside
the restricting set. -/
theorem absolute {n : ℕ} (φ : SetTheorySemisentence n) (e : Fin (n+1) → W) :
    (W ⊧/e (within φ)) ↔ (V ⊧/(i ∘ e) (within φ)) := by
  have term {n} {t : Fin n → W} (q : ClosedSemiterm ℒₛₑₜ n) :
      q.val (i ∘ t) Empty.elim = i (q.val t Empty.elim) := by
    cases q with
    | bvar k => rfl
    | fvar k => exact Empty.elim k
    | func f _ => exact Empty.elim f
  induction φ using Semiformula.rec' with
  | @hrel m _ r v =>
    simp only [within,Semiformula.eval_castLE]
    let t : Fin m → W := fun k => e k.castSucc
    cases r
    · change (v 0).val t Empty.elim = (v 1).val t Empty.elim ↔
        (v 0).val (i ∘ t) Empty.elim = (v 1).val (i ∘ t) Empty.elim
      rw [term,term,p.injective.eq_iff]
    · change (v 0).val t Empty.elim ∈ (v 1).val t Empty.elim ↔
        (v 0).val (i ∘ t) Empty.elim ∈ (v 1).val (i ∘ t) Empty.elim
      rw [term,term,p.membership]
  | @hnrel m _ r v =>
    simp only [within,Semiformula.eval_castLE]
    let t : Fin m → W := fun k => e k.castSucc
    cases r
    · change (v 0).val t Empty.elim ≠ (v 1).val t Empty.elim ↔
        (v 0).val (i ∘ t) Empty.elim ≠ (v 1).val (i ∘ t) Empty.elim
      rw [term,term,p.injective.ne_iff]
    · change (v 0).val t Empty.elim ∉ (v 1).val t Empty.elim ↔
        (v 0).val (i ∘ t) Empty.elim ∉ (v 1).val (i ∘ t) Empty.elim
      rw [term,term,p.membership]
  | hverum => simp [within]
  | hfalsum => simp [within]
  | hand a b ih ig => exact and_congr (ih e) (ig e)
  | hor a b ih ig => exact or_congr (ih e) (ig e)
  | hall a ih =>
    simp only [within,Semiformula.eval_ball,guard_iff]
    constructor
    · intro all y hy
      obtain ⟨x,hx,rfl⟩ := p.initial _ hy
      simpa only [Matrix.comp_vecCons''] using (ih (x :> e)).mp (all x hx)
    intro all x hx
    apply (ih (x :> e)).mpr
    simpa only [Matrix.comp_vecCons''] using all (i x) ((p.membership _ _).mpr hx)
  | hexs a ih =>
    simp only [within,Semiformula.eval_bexs,guard_iff]
    constructor
    · rintro ⟨x,hx,hit⟩
      exact ⟨i x,(p.membership _ _).mpr hx,by simpa only [Matrix.comp_vecCons''] using (ih (x :> e)).mp hit⟩
    rintro ⟨y,hy,hit⟩
    obtain ⟨x,hx,rfl⟩ := p.initial _ hy
    exact ⟨x,hx,(ih (x :> e)).mpr (by simpa only [Matrix.comp_vecCons''] using hit)⟩

variable [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭]

theorem layer_eq (m : ℕ) (a : W) : i (layer a m) = layer (i a) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [layer,p.power,ih,← layer]

theorem local_absolute (R : SetTheorySemisentence 4) (m : ℕ) (a q x y : W) :
    (W ⊧/![a,q,x,y] (localTest R m)) ↔ (V ⊧/![i a,i q,i x,i y] (localTest R m)) := by
  rw [localTest_iff,localTest_iff]
  simpa [layer_eq p] using absolute p R ![a,q,x,y,layer a m]

/-- W verifies Collection on w even when witnesses are tested over
the m-fold power set of w. Parameters and inputs still come from w. -/
theorem collect_inside (R : SetTheorySemisentence 4) (m : ℕ) :
    Collection w (localTest R m) := by
  intro q hq b hb total
  have out : ∀ x ∈ i b, ∃ y ∈ i w, V ⊧/![i w,i q,x,y] (localTest R m) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := p.initial b hx
    obtain ⟨y,hy,yes⟩ := total a ha
    exact ⟨i y,(p.membership _ _).mpr hy,(local_absolute p R m w q a y).mp yes⟩
  obtain ⟨z,hz,bound⟩ := collect p.regions (localTest R m) _
    ((p.membership _ _).mpr hq) _ ((p.membership _ _).mpr hb) out
  obtain ⟨t,ht,rfl⟩ := p.initial w hz
  refine ⟨t,ht,fun x hx => ?_⟩
  obtain ⟨y,hy,yes⟩ := bound (i x) ((p.membership _ _).mpr hx)
  obtain ⟨v,hv,rfl⟩ := p.initial t hy
  exact ⟨v,hv,(local_absolute p R m w q x v).mpr yes⟩

end Higher

end Cardinals.Triples
end
