module
public import Replay.WEmbed

@[expose] public section

/-! The internal test implies elementarity for every standard formula.
The only tuple operations used are constants and changing one coordinate.
An external infinite assignment need not have any code in the model. -/

set_option autoImplicit false
namespace Replay.Refutation.Hilbert.W

abbrev Points {D : Type} (R : D → D → Prop) (a : D) := { x // R x a }

variable {D : Type} {R : D → D → Prop} {j a b o r : D}

def induced (R : D → D → Prop) (a : D) (x y : Points R a) := R x.val y.val

noncomputable def FunTo.atPoint (h : FunTo R j a b) (x : Points R a) : Points R b :=
  ⟨Classical.choose (h.1.2 _ x.property).exists,
    h.2 _ _ (Classical.choose_spec (h.1.2 _ x.property).exists)⟩

theorem FunTo.atPoint_app (h : FunTo R j a b) (x : Points R a) :
    App R j x.val (h.atPoint x).val :=
  Classical.choose_spec (h.1.2 _ x.property).exists

namespace Cyl

/-- Basic closure of the internally available tuples. -/
structure Patches (R : D → D → Prop) (o a : D) : Prop where
  constant : ∀ x, R x a → ∃ s, FunTo R s o a ∧ ∀ i, R i o → App R s i x
  change : ∀ s, FunTo R s o a → ∀ i, R i o → ∀ x, R x a →
    ∃ t, FunTo R t o a ∧ Away R o s t i ∧ App R t i x

variable {c : ℕ → Points R o}

def span : Form → ℕ
  | .bot => 0
  | .mem i k | .eq i k => max i k + 1
  | .imp p q => max (span p) (span q)
  | .all _ p => span p

def Hits (c : ℕ → Points R o) (s : D) (σ : ℕ → Points R a) (n : ℕ) :=
  ∀ i, i < n → App R s (c i).val (σ i).val

theorem Hits.assign_at (hc : Function.Injective c)
    {s t : D} {σ : ℕ → Points R a} {n i : ℕ}
    (h : Hits c s σ n) (ha : Away R o s t (c i).val)
    (x : Points R a) (hx : App R t (c i).val x.val) :
    Hits c t (assign σ i x) n := by
  intro k hk
  by_cases he : k = i
  · subst k
    simpa [assign] using hx
  rw [assign,ite_eq_right he]
  exact ha _ (c k).property (fun e => he (hc (Subtype.ext e))) _ (h _ hk)

def Tests (c : ℕ → Points R o) (a : D) (f : Form) (p : D) :=
  ∀ s, FunTo R s o a → ∀ σ : ℕ → Points R a,
    Hits c s σ (span f) → (R s p ↔ f.eval (induced R a) σ)

variable {f g : Form} {p u v : D} {i k : ℕ}

theorem test_imp (hp : Tests c a f p) (hu : Tests c a g u)
    (h : Implies R o a p u v) : Tests c a (.imp f g) v := by
  intro s hs σ hh
  rw [h s hs,Form.eval,hp s hs σ (fun m hm => hh m (lt_of_lt_of_le hm (le_max_left _ _))),
    hu s hs σ (fun m hm => hh m (lt_of_lt_of_le hm (le_max_right _ _)))]

theorem test_all (ha : Patches R o a) (hc : Function.Injective c)
    (hp : Tests c a f p) (h : Quantify R o a p (c i).val u) :
    Tests c a (.all i f) u := by
  intro s hs σ hh
  rw [h s hs,Form.eval]
  constructor
  · intro hall x
    obtain ⟨t,ht,haway,hx⟩ := ha.change s hs _ (c i).property _ x.property
    exact (hp t ht _ (hh.assign_at hc haway x hx)).mp (hall t ht haway)
  intro hall t ht haway
  let x := ht.atPoint (c i)
  exact (hp t ht _ (hh.assign_at hc haway x (ht.atPoint_app _))).mpr (hall x)

/-- Each standard formula determines a pair in every closed relation. -/
theorem Closed.test (h : Closed R j o a b r) (ha : Patches R o a) (hb : Patches R o b)
    (hc : Function.Injective c) (f : Form) :
    ∃ p q, App R r p q ∧ Tests c a f p ∧ Tests c b f q := by
  obtain ⟨bot,eq,mem,impl,all,_⟩ := h
  induction f with
  | bot =>
    obtain ⟨p,q,hpq,hp,hq⟩ := bot
    exact ⟨p,q,hpq,fun s hs _ _ => iff_false_intro (hp s hs),
      fun t ht _ _ => iff_false_intro (hq t ht)⟩
  | eq i k =>
    obtain ⟨p,q,hpq,hp,hq⟩ := eq _ (c i).property _ (c k).property
    refine ⟨p,q,hpq,?_,?_⟩
    · intro s hs σ hh
      exact (hp s hs _ (hh i (Nat.lt_succ_of_le (le_max_left _ _)))
        _ (hh k (Nat.lt_succ_of_le (le_max_right _ _)))).trans Subtype.val_inj
    intro t ht σ hh
    exact (hq t ht _ (hh i (Nat.lt_succ_of_le (le_max_left _ _)))
      _ (hh k (Nat.lt_succ_of_le (le_max_right _ _)))).trans Subtype.val_inj
  | mem i k =>
    obtain ⟨p,q,hpq,hp,hq⟩ := mem _ (c i).property _ (c k).property
    refine ⟨p,q,hpq,?_,?_⟩
    · intro s hs σ hh
      exact hp s hs _ (hh i (Nat.lt_succ_of_le (le_max_left _ _)))
        _ (hh k (Nat.lt_succ_of_le (le_max_right _ _)))
    intro t ht σ hh
    exact hq t ht _ (hh i (Nat.lt_succ_of_le (le_max_left _ _)))
      _ (hh k (Nat.lt_succ_of_le (le_max_right _ _)))
  | imp f g hf hg =>
    obtain ⟨p,q,hpq,hp,hq⟩ := hf
    obtain ⟨u,v,huv,hu,hv⟩ := hg
    obtain ⟨w,z,hwz,hw,hz⟩ := impl _ _ hpq _ _ huv
    exact ⟨w,z,hwz,test_imp hp hu hw,test_imp hq hv hz⟩
  | all i f hf =>
    obtain ⟨p,q,hpq,hp,hq⟩ := hf
    obtain ⟨u,v,huv,hu,hv⟩ := all _ _ hpq _ (c i).property
    exact ⟨u,v,huv,test_all ha hc hp hu,test_all hb hc hq hv⟩

theorem Patches.realize (ha : Patches R o a) (hc : Function.Injective c)
    (σ : ℕ → Points R a) (n : ℕ) :
    ∃ s, FunTo R s o a ∧ Hits c s σ n := by
  induction n with
  | zero =>
    obtain ⟨s,h,_⟩ := ha.constant _ (σ 0).property
    exact ⟨s,h,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  | succ n ih =>
    obtain ⟨s,hs,hh⟩ := ih
    obtain ⟨t,ht,haway,hx⟩ := ha.change _ hs _ (c n).property _ (σ n).property
    refine ⟨t,ht,fun k hk => ?_⟩
    by_cases he : k = n
    · subst k
      exact hx
    exact haway _ (c k).property (fun e => he (hc (Subtype.ext e))) _ (hh _ (by omega))

/-- Match only the finitely many coordinates used by a formula. -/
theorem Patches.matched (ha : Patches R o a) (hb : Patches R o b)
    (hc : Function.Injective c) (hj : FunTo R j a b) (σ : ℕ → Points R a) (n : ℕ) :
    ∃ s t, FunTo R s o a ∧ FunTo R t o b ∧ Mapped R j o s t ∧
      Hits c s σ n ∧ Hits c t (hj.atPoint ∘ σ) n := by
  induction n with
  | zero =>
    obtain ⟨s,hs,hx⟩ := ha.constant _ (σ 0).property
    obtain ⟨t,ht,hy⟩ := hb.constant _ (hj.atPoint (σ 0)).property
    refine ⟨s,t,hs,ht,?_,fun _ e => (Nat.not_lt_zero _ e).elim,
      fun _ e => (Nat.not_lt_zero _ e).elim⟩
    intro l hl x hx' y hy'
    have e := (hs.1.2 _ hl).unique hx' (hx _ hl)
    subst x
    rw [(hj.1.2 _ (σ 0).property).unique hy' (hj.atPoint_app _)]
    exact hy _ hl
  | succ n ih =>
    obtain ⟨s,t,hs,ht,hm,hx,hy⟩ := ih
    obtain ⟨u,hu,us,xu⟩ := ha.change _ hs _ (c n).property _ (σ n).property
    obtain ⟨v,hv,vt,yv⟩ := hb.change _ ht _ (c n).property _ (hj.atPoint (σ n)).property
    refine ⟨u,v,hu,hv,?_,?_,?_⟩
    · intro l hl x hx' y hy'
      by_cases he : l = (c n).val
      · subst l
        have e := (hu.1.2 _ (c n).property).unique hx' xu
        subst x
        rw [(hj.1.2 _ (σ n).property).unique hy' (hj.atPoint_app _)]
        exact yv
      obtain ⟨z,hz⟩ := (hs.1.2 _ hl).exists
      have e := (hu.1.2 _ hl).unique hx' (us _ hl he _ hz)
      subst x
      exact vt _ hl he _ (hm _ hl _ hz _ hy')
    · intro k hk
      by_cases he : k = n
      · subst k
        exact xu
      exact us _ (c k).property (fun e => he (hc (Subtype.ext e))) _ (hx _ (by omega))
    intro k hk
    by_cases he : k = n
    · subst k
      exact yv
    exact vt _ (c k).property (fun e => he (hc (Subtype.ext e))) _ (hy _ (by omega))

theorem indices (ho : Omega R o) (irr : ∀ x, ¬ R x x) :
    ∃ c : ℕ → Points R o, Function.Injective c := by
  have init : ∃ x, R x o := by
    by_contra! h
    exact ho.1.2.1 h
  obtain ⟨x,hx⟩ := init
  have step (p : Points R o) : ∃ q : Points R o, R p.val q.val := by
    obtain ⟨y,hy,hpy⟩ := ho.1.2.2 _ p.property
    exact ⟨⟨y,hy⟩,hpy⟩
  choose nextPoint move using step
  let c : ℕ → Points R o := Nat.rec ⟨x,hx⟩ (fun _ p => nextPoint p)
  have lt (i k : ℕ) (hik : i < k) : R (c i).val (c k).val := by
    induction k, hik using Nat.le_induction with
    | base => exact move (c i)
    | succ k _ ih =>
      exact (ho.1.1.2 _ (c (k+1)).property).1 _ (move (c k)) _ ih
  refine ⟨c,fun i k he => ?_⟩
  rcases lt_trichotomy i k with h|h|h
  · exact (irr _ (he ▸ lt i k h : R (c k).val (c k).val)).elim
  · exact h
  exact (irr _ (he ▸ lt k i h : R (c k).val (c k).val)).elim

end Cyl

/-- Elementarity for every standard formula, including with arbitrary
external parameters in the source of the embedding. -/
theorem Elementary.preserves (h : Elementary R j a b) (irr : ∀ x, ¬ R x x)
    (ha : ∀ w, Omega R w → Cyl.Patches R w a)
    (hb : ∀ w, Omega R w → Cyl.Patches R w b)
    (f : Form) (σ : ℕ → Points R a) :
    f.eval (induced R a) σ ↔ f.eval (induced R b) (h.1.atPoint ∘ σ) := by
  obtain ⟨o,ho,r,hr⟩ := h.2
  obtain ⟨c,hc⟩ := Cyl.indices ho irr
  obtain ⟨p,q,hpq,hp,hq⟩ := hr.test (ha o ho) (hb o ho) hc f
  obtain ⟨s,t,hs,ht,hm,hx,hy⟩ := (ha o ho).matched (hb o ho) hc h.1 σ (Cyl.span f)
  exact (hp s hs _ hx).symm.trans
    ((hr.2.2.2.2.2 _ _ hpq _ hs _ ht hm).trans (hq t ht _ hy))

end Replay.Refutation.Hilbert.W
