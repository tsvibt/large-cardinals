module
public import Replay.WCode

@[expose] public section

/-! Reading a model code in an arbitrary (possibly nonstandard) arithmetic.
On each standard formula the internal satisfaction table is correct on the
actual structure. All external assignments are covered by finite changes. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Coded
open Host Product.Family

variable {X S : Type} [LinearOrder X] {M : Model X S}

def initial (h : M.Basic) : InitialMap natOps M.ops := by
  let f : Fuel X := ⟨M.ops.base,M.ops.next,h.least,h.next_le,fun x hx => h.pred x hx.ne'⟩
  have add (i j : ℕ) : f.numeral (i+j) = M.ops.plus (f.numeral i) (f.numeral j) := by
    induction j with
    | zero => exact (h.add_zero _).symm
    | succ j ih =>
      rw [Nat.add_succ,Fuel.numeral,ih]
      exact (h.add_next _ _).symm
  refine ⟨f.numeral,f.numeral_strict.injective,fun _ _ => f.numeral_strict.le_iff_le,
    fun _ _ hp => f.numeral_down hp,rfl,fun _ => rfl,add,?_⟩
  intro i j
  change f.numeral (i*j) = M.ops.times (f.numeral i) (f.numeral j)
  induction j with
  | zero => exact (h.mul_zero _).symm
  | succ j ih =>
    rw [Nat.mul_succ,add,ih]
    exact (h.mul_next _ _).symm

variable {v e g r : S} {σ : X → X → X} (H : Frame M v e g r σ)
  (ι : InitialMap natOps M.ops)

def restrict (σ : X → X → X) (w : X) (i : ℕ) := σ w (ι.embed i)

include H in
theorem Frame.update {w u : X} {i : ℕ} (h : edge M e w (ι.embed i) u) :
    restrict ι σ u = assign (restrict ι σ w) i (σ u (ι.embed i)) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [restrict,assign]
  simp only [assign,hj,↓reduceIte,restrict]
  exact (H.ed _ _ _).mp h _ (fun he => hj (ι.inj he))

include H in
theorem Frame.eval {ax : ArForm} (t : Truth M v e ax) (f : Form) (w : X) :
    truth M v (ι.embed f.code) w ↔ f.eval (relation M r) (restrict ι σ w) := by
  have pk (x y : ℕ) : ι.embed (pack natOps x y) = pack M.ops (ι.embed x) (ι.embed y) := by
    simp only [pack,ι.plus,ι.next,ι.times]
  have one : ι.embed 1 = M.ops.next M.ops.base :=
    (ι.next 0).trans (congrArg M.ops.next ι.base)
  have two : ι.embed 2 = M.ops.next (M.ops.next M.ops.base) :=
    (ι.next 1).trans (congrArg M.ops.next one)
  have third : ι.embed 3 = three M.ops := (ι.next 2).trans (congrArg M.ops.next two)
  have four : ι.embed 4 = M.ops.next (three M.ops) := (ι.next 3).trans (congrArg M.ops.next third)
  induction f generalizing w with
  | bot =>
    rw [Form.code,one,Form.eval]
    exact iff_false_intro (t.reject w)
  | eq i j => rw [Form.code,pk,pk,one]; exact H.eq _ _ _
  | mem i j => rw [Form.code,pk,pk,two]; exact H.mem _ _ _
  | imp a b ih jh =>
    rw [Form.code,pk,pk,third,Form.eval]
    exact (t.impl _ _ _).trans (imp_congr (ih w) (jh w))
  | all i a ih =>
    rw [Form.code,pk,pk,four,Form.eval]
    refine (t.all _ _ _).trans ⟨fun h x => ?_,fun h u hu => ?_⟩
    · obtain ⟨u,hu,hx⟩ := H.onto w (ι.embed i) x
      have ha := (ih u).mp (h u hu)
      rwa [H.update ι hu,hx] at ha
    apply (ih u).mpr
    rw [H.update ι hu]
    exact h _

private def bound : Form → ℕ
  | .bot => 0
  | .eq i j | .mem i j => max i j + 1
  | .imp a b => max (bound a) (bound b)
  | .all _ a => bound a

omit [LinearOrder X] in
private theorem agree (f : Form) (R : X → X → Prop) {s t : ℕ → X}
    (h : ∀ i, i < bound f → s i = t i) : f.eval R s ↔ f.eval R t := by
  induction f generalizing s t with
  | bot => rfl
  | eq i j | mem i j =>
    simp only [bound] at h
    rw [Form.eval,Form.eval,h i (by omega),h j (by omega)]
  | imp a b ih jh =>
    rw [Form.eval,Form.eval]
    exact imp_congr (ih (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))))
      (jh (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))))
  | all i a ih =>
    rw [Form.eval,Form.eval]
    refine forall_congr' fun x => ih fun j hj => ?_
    simp only [assign,h j hj]

include H in
theorem Frame.realize (s : ℕ → X) (n : ℕ) :
    ∃ w, ∀ i, i < n → restrict ι σ w i = s i := by
  induction n with
  | zero => exact ⟨M.ops.base,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨w,h⟩ := ih
    obtain ⟨u,hu,hx⟩ := H.onto w (ι.embed n) (s n)
    refine ⟨u,fun i hi => ?_⟩
    rw [H.update ι hu,hx,assign]
    split
    · subst i; rfl
    exact h i (by omega)

/-- Any nonstandard code also yields a model for the externally
specified axioms. This direction alone would not handle a proof
of nonstandard length. -/
theorem read_model {ax : ArForm} {A : Form → Prop} (ha : Adequate ax A)
    (basic : M.Basic) (ns : List X) (ss : List S) (h : M.eval (model ax) ns ss) :
    ∃ r : S, Models (relation M r) A := by
  obtain ⟨r,g,e,v,σ,F,t⟩ := (model_eval _ _ _ ax).mp h
  refine ⟨r,fun f hf s => ?_⟩
  let j := initial basic
  obtain ⟨w,hw⟩ := F.realize j s (bound f)
  exact (agree f _ hw).mp ((F.eval j t f w).mp
    (t.axioms _ ((j.absolute ax [f.code]).mp (ha.1 f hf)) w))

end Replay.Refutation.Hilbert.Coded
