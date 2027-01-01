module
public import Replay.PABeta

@[expose] public section

/-! Definability and totality of powers of two by coded doubling runs.
All inductions below apply to formulas of ordinary arithmetic. -/
set_option autoImplicit false
namespace Replay.Host.PA
variable {X : Type} [CommSemiring X] [LinearOrder X]

def Doubling (a b n : X) : Prop :=
  Beta a b 0 1 ∧ ∀ i, i < n → ∀ r, Beta a b i r → Beta a b (i+1) (r+r)

def ExpGraph (n y : X) : Prop :=
  ∃ a b, Doubling a b n ∧ Beta a b n y

theorem exp_form {V : Type} [Frame X V] {n y : V → X} (hn : Term X n) (hy : Term X y) :
    Form X (fun z => ExpGraph (n z) (y z)) := by
  unfold ExpGraph Doubling
  apply Form.ex
  apply Form.ex
  refine .conj (.conj (beta_form (.lift .top) .top (.const _) (.const _)) ?_)
    (beta_form (.lift .top) .top hn.lift.lift hy.lift.lift)
  apply Form.all
  refine .imp (.lt .top hn.lift.lift.lift) ?_
  apply Form.all
  exact .imp (beta_form (.lift (.lift (.lift .top))) (.lift (.lift .top)) (.lift .top) .top)
    (beta_form (.lift (.lift (.lift .top))) (.lift (.lift .top))
      (.add (.lift .top) (.const 1)) (.add .top .top))

variable [IsStrictOrderedRing X] [Discrete X] (ind : Induction X)
include ind

theorem ExpGraph.start : ExpGraph (0 : X) 1 := by
  obtain ⟨a,b,h,_⟩ := beta_extend ind 0 0 0 1
  exact ⟨a,b,⟨h,fun i hi => (not_lt_of_ge zero_le hi).elim⟩,h⟩

theorem ExpGraph.step {n y : X} (h : ExpGraph n y) : ExpGraph (n+1) (y+y) := by
  obtain ⟨a,b,⟨hz,hs⟩,hy⟩ := h
  obtain ⟨c,d,hn,hold⟩ := beta_extend ind a b (n+1) (y+y)
  have hl : n < n+1 := (succ_le _ _).mp le_rfl
  refine ⟨c,d,⟨hold 0 (lt_of_le_of_lt zero_le hl) 1 hz,?_⟩,hn⟩
  intro i hi r hr
  have hin := (add_le_add_iff_right (1 : X)).mp ((succ_le _ _).mpr hi)
  rcases hin.eq_or_lt with rfl|hlt
  · rwa [Rem.unique hr (hold _ hi y hy)]
  obtain ⟨s,hb⟩ := rem_exists ind a (m := CRT.modulus b i)
    (lt_of_le_of_lt zero_le (CRT.lt_modulus _ _))
  rw [Rem.unique hr (hold _ hi _ hb)]
  exact hold _ (add_lt_add_left hlt 1) _ (hs i hlt s hb)

theorem exp_total (n : X) : ∃ y, ExpGraph n y :=
  ind (fun i => ∃ y, ExpGraph i y) (.ex (exp_form (.lift .input) .top))
    ⟨1,ExpGraph.start ind⟩ (fun _ ⟨_,h⟩ => ⟨_,ExpGraph.step ind h⟩) n

theorem ExpGraph.unique {n x y : X} (hx : ExpGraph n x) (hy : ExpGraph n y) : x = y := by
  obtain ⟨a,b,⟨ha,hs⟩,hx⟩ := hx
  obtain ⟨c,d,⟨hc,ht⟩,hy⟩ := hy
  let P := fun i => i ≤ n → ∃ z, Beta a b i z ∧ Beta c d i z
  have hf : Form X P :=
    .imp (.le .input (.const n)) (.ex
      (.conj (beta_form (.const a) (.const b) (.lift .input) .top)
        (beta_form (.const c) (.const d) (.lift .input) .top)))
  have step (i : X) (ih : P i) : P (i+1) := by
    intro h
    have hl := (succ_le _ _).mp h
    obtain ⟨z,hz,hz'⟩ := ih hl.le
    exact ⟨z+z,hs i hl z hz,ht i hl z hz'⟩
  obtain ⟨_,hu,hv⟩ := ind P hf (fun _ => ⟨1,ha,hc⟩) step n le_rfl
  exact (Rem.unique hx hu).trans (Rem.unique hv hy)

noncomputable def powTwo (n : X) : X := (exp_total ind n).choose

theorem exp_iff (n y : X) : ExpGraph n y ↔ powTwo ind n = y :=
  ⟨fun h => ExpGraph.unique ind (exp_total ind n).choose_spec h,
   fun h => h ▸ (show ExpGraph n (powTwo ind n) from (exp_total ind n).choose_spec)⟩

noncomputable def powers : Powers X where
  exp := powTwo ind
  zero := (exp_iff ind _ _).mp (ExpGraph.start ind)
  step i := (exp_iff ind _ _).mp (ExpGraph.step ind (exp_total ind i).choose_spec)
  form := by
    intro V ctx i y hi hy
    simpa only [exp_iff ind] using exp_form hi hy

end Replay.Host.PA
