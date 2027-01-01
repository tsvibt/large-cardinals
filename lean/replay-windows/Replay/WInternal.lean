module
public import Replay.WRead

@[expose] public section

/-! The numerical test for a schema in arbitrary arithmetic. Only the
template is standard. Its parameter can be any internal code. -/
set_option autoImplicit false
namespace Replay.Refutation.Hilbert.Coded
open Product.Family Host

variable {X S : Type} [LinearOrder X] {M : Model X S}
  (ι : InitialMap natOps M.ops)

def instanceAt (c : X) : Template → X
  | .hole => c
  | .bot => M.ops.next M.ops.base
  | .mem i j => memCode M (ι.embed i) (ι.embed j)
  | .eq i j => eqCode M (ι.embed i) (ι.embed j)
  | .imp a b => impCode M.ops (instanceAt c a) (instanceAt c b)
  | .all i a => genCode M.ops (ι.embed i) (instanceAt c a)

private theorem num (n : ℕ) (xs : List X) :
    (binary n).eval M.ops xs = ι.embed n := by
  rw [binary_closed]
  simpa only [binary_eval,List.map_nil] using (ι.terms (binary n) []).symm

/-- No estimate on the size of the nonstandard instance is needed.
The verifier supplies the children and we identify their parent. -/
theorem parsed (t : Template) (i j : ℕ) (vs : List X) (h : (t.matchesAt i j).sat M.ops vs) :
    vs.getD i M.ops.base = instanceAt ι (vs.getD j M.ops.base) t := by
  induction t generalizing i j vs with
  | hole | bot => exact h
  | mem | eq =>
    simp only [Template.matchesAt,ArForm.sat,Code.pair,ArTerm.eval,num ι] at h
    exact h
  | imp a b ha hb =>
    obtain ⟨x,_,y,_,eq,hx,hy⟩ := h
    have a' : x = instanceAt ι (vs.getD j M.ops.base) a := ha 1 (j+2) (y::x::vs) hx
    have b' : y = instanceAt ι (vs.getD j M.ops.base) b := hb 0 (j+2) (y::x::vs) hy
    subst x y
    exact eq
  | all k a ha =>
    obtain ⟨x,_,eq,hx⟩ := h
    have a' : x = instanceAt ι (vs.getD j M.ops.base) a := ha 0 (j+1) (x::vs) hx
    subst x
    simp only [ArForm.sat,Code.pair,ArTerm.eval,num ι] at eq
    exact eq

theorem scheme (t : Template) (z : X) (h : t.test.sat M.ops [z]) :
    ∃ c, z = instanceAt ι c t := by
  obtain ⟨c,_,hc⟩ := h
  exact ⟨c,parsed ι t 1 0 [c,z] hc⟩

/-- Satisfaction alone. No axiom test or reference to proofs. -/
structure Satisfaction (M : Model X S) (v e : S) : Prop where
  init : ∀ w, truth M v M.ops.base w
  reject : ∀ w, ¬ truth M v (M.ops.next M.ops.base) w
  impl : ∀ a b w, truth M v (impCode M.ops a b) w ↔ (truth M v a w → truth M v b w)
  all : ∀ a i w, truth M v (genCode M.ops i a) w ↔ ∀ u, edge M e w i u → truth M v a u

variable {v e g r : S} {σ : X → X → X} (F : Frame M v e g r σ) (T : Satisfaction M v e)

include F T in
theorem standard_truth (f : Form) (w : X) :
    truth M v (ι.embed f.code) w ↔ f.eval (relation M r) (restrict ι σ w) := by
  have t : Truth M v e (.neg (.eq .zero .zero)) :=
    ⟨T.init,T.reject,fun _ h => (h rfl).elim,T.impl,T.all,
      fun w i => (F.ed w i w).mpr fun _ _ => rfl⟩
  exact F.eval ι t _ _

/-- Two free argument slots. Positions 2 and 3 are universally
quantified and all other positions hold the given parameters. -/
def slice (v : S) (σ : X → X → X) (c w x y : X) : Prop :=
  ∀ t, σ t (ι.embed 0) = x → σ t (ι.embed 1) = y →
    (∀ i, i ≠ ι.embed 0 → i ≠ ι.embed 1 → i ≠ ι.embed 2 → i ≠ ι.embed 3 → σ t i = σ w i) →
      truth M v c t

def close (w t : X) (σ : X → X → X) :=
  ∀ i, i ≠ ι.embed 0 → i ≠ ι.embed 1 → i ≠ ι.embed 2 → i ≠ ι.embed 3 → σ t i = σ w i

private theorem ne {i j : ℕ} (h : i ≠ j) : ι.embed i ≠ ι.embed j :=
  fun he => h (ι.inj he)

include F in
theorem along {i : ℕ} {w u : X} (h : edge M e w (ι.embed i) u) (j : ℕ) (hj : j ≠ i) :
    σ u (ι.embed j) = σ w (ι.embed j) :=
  (F.ed _ _ _).mp h _ (ne ι hj)

include F T in
theorem body {w t : X} (c : X) (h : close ι w t σ) :
    truth M v (instanceAt ι c Schemas.body) t ↔
      slice ι v σ c w (σ t (ι.embed 0)) (σ t (ι.embed 1)) := by
  simp only [Schemas.body,instanceAt,T.all]
  constructor
  · intro hb z zero one rest
    obtain ⟨u,hu,h2⟩ := F.onto t (ι.embed 2) (σ z (ι.embed 2))
    refine hb u hu z ((F.ed _ _ _).mpr fun i hi => ?_)
    by_cases two : i = ι.embed 2
    · subst i; exact h2.symm
    rw [(F.ed _ _ _).mp hu i two]
    by_cases ez : i = ι.embed 0
    · subst i; exact zero
    by_cases eo : i = ι.embed 1
    · subst i; exact one
    exact (rest i ez eo two hi).trans (h i ez eo two hi).symm
  intro hs u hu z hz
  apply hs z
  · exact (along ι F hz 0 (by decide)).trans (along ι F hu 0 (by decide))
  · exact (along ι F hz 1 (by decide)).trans (along ι F hu 1 (by decide))
  intro i a b d f
  rw [(F.ed _ _ _).mp hz i f,(F.ed _ _ _).mp hu i d,h i a b d f]

end Replay.Refutation.Hilbert.Coded
