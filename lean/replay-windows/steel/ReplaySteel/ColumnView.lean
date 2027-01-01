module
public import ReplaySteel.FeedbackNumbers

@[expose] public section
/-! The public pair survives right-to-left packing of the tail.
Relate the numerical output predicate to a board leaf given the view table
on this tuple. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
open Classical
variable {V : Type} [L.Structure V] [IsZFC V] {s σ : V} {n a : NatObj V}

theorem PolicyCode.reply_number (h : PolicyCode n s σ a) (w : NatObj V) :
    ∃ v : NatObj V, ∀ j, j < n → (probe V).digit v j =
      (binary V).move ((probe V).digit a zero) a w j := by
  obtain ⟨v,hv,e⟩ := onto n.mem (reply_mem s σ n.val (word n.val w.val))
  refine ⟨⟨v,hv⟩,fun j hj => Bool.eq_iff_iff.mpr ?_⟩
  rw [h.2 w j hj,← e,word,mem_sep,and_iff_right (show j.val ∈ n.val from hj)]
  exact digit_true _ _

theorem PolicyCode.parity (h : PolicyCode n s σ a) (i : NatObj V) :
    (probe V).digit a zero ≠ (probe V).digit i zero ↔
      (i.val ∈ (evs : V) ↔ s = ∅) := by
  have e : (probe V).digit i zero = true ↔ i.val ∉ (evs : V) :=
    (digit_true i zero).trans (bit_zero _)
  rw [ne_eq,Bool.eq_iff_iff,h.1,e]
  tauto

def Public (d x y r : V) : Prop :=
  ∀ j, j ∈ (omega : V) → ∀ z, pfst (stack d j (app r j) z) =
    opair (cut x (succ j)) (cut y (succ j))

theorem public_start (x y : V) : Public ∅ x y (start x y) := by
  intro j hj z
  rw [stack_zero,pfst_opair,start,app_lam hj]

theorem public_push {d x y r : V} (hd : d ∈ (omega : V)) (h : Public d x y r) (b : V) :
    Public (succ d) x y (push r b) := by
  intro j hj z
  rw [push,app_lam hj]
  rw [stack_push hd,h _ hj]

theorem column_word (n w j : NatObj V) (hj : j < n) :
    columnKey j.val (cut (word n.val w.val) (succ j.val)) =
      (prefixKey w (next j)).val := by
  have eq (u m : V) : cut (cut u m) m = cut u m := by
    apply SetModel.ext
    intro i
    rw [cut,mem_sep,cut,mem_sep]
    tauto
  rw [columnKey,eq,prefix_cut n.mem hj]
  rfl

/-- The table H restricted to one suffix Z at length D. This assertion
concerns just the packed tail, independently of the board and its outputs. -/
def Reads (U : Uniform.Spec (NatObj V)) (Z : NatObj V) (r : V) : Prop :=
  ∀ j : NatObj V, j < U.N → ∀ Y : NatObj V, Uniform.view (binary V) U U.D Z j Y ↔
    Y.val = psnd (stack U.D.val j.val (app r j.val) ∅)

theorem uniform_output_iff (U : Uniform.Spec (NatObj V)) (p a w Z v u : NatObj V)
    {r : V} (reads : Reads U Z r)
    (pub : Public U.D.val
      (word U.N.val (if (probe V).digit a zero then v else w).val)
      (word U.N.val (if (probe V).digit a zero then w else v).val) r) :
    Uniform.output (binary V) U p a w Z v u ↔
      (∀ j, j < U.N → (probe V).digit v j =
        (binary V).move ((probe V).digit a zero) a w j) ∧ OutputDigits U.D U.N p u r := by
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  let Y : NatObj V := ⟨_,stack_mem U.D.mem j.mem (app r j.val) empty_mem_omega⟩
  have only (y : NatObj V) : Uniform.view (binary V) U U.D Z j y ↔ y = Y :=
    (reads j hj y).trans ⟨fun e => NatObj.ext (x := y) (y := Y) e,fun e => congrArg NatObj.val e⟩
  simp only [only,exists_eq_left]
  rw [Bool.eq_iff_iff]
  apply iff_congr Iff.rfl
  rw [pack]
  dsimp only
  rw [pub j.val j.mem,pfst_opair,psnd_opair,column_word _ _ j hj,column_word _ _ j hj]
  exact digit_true _ _

/-- Use the actual Uniform.output test at a completed challenge. The
table hypothesis describes the suffix column only. The universal conclusion
covers representatives with arbitrary digits above the horizon. -/
theorem finish_uniform (U : Uniform.Spec (NatObj V)) (G f p a w Z : NatObj V)
    (k c l B t S R s σ m r : V) (hr : r ∈ states U.D.val)
    (hs : SectionFormula U.N G f p) (ha : PolicyCode U.N s σ a)
    (reads : Reads U Z r)
    (pub : Public U.D.val
      (if s = ∅ then reply s σ U.N.val (word U.N.val w.val) else word U.N.val w.val)
      (if s = ∅ then word U.N.val w.val else reply s σ U.N.val (word U.N.val w.val)) r)
    (h : WinsTail U.N.val U.D.val (game U.D U.N G) (ctx (succ k) c l B t S R)
      (job s (app (game U.D U.N G) (word U.N.val f.val)) m ∅ r)) :
    (∃ v u, Uniform.output (binary V) U p a w Z v u) ∧
    ∀ v u, Uniform.output (binary V) U p a w Z v u →
      ∃ (q b : NatObj V) (side τ i : V), Relay.sectionCode (binary V) U.N G u q ∧
        Legal U.N.val side τ ∧ PolicyCode U.N side τ b ∧ Inspect U.N.val R l c i ∧
        ReplaySteel.Internal.Finite.Wins U.N.val U.D.val (game U.D U.N G)
          (After U.N.val U.D.val (game U.D U.N G) k l B t S R s (word U.N.val u.val) side τ i) := by
  obtain ⟨u,hu,step⟩ := finish_numbers U.D U.N G f p k c l B t S R s m r hr hs h
  have read (v : NatObj V) (hv : ∀ j, j < U.N → (probe V).digit v j =
      (binary V).move ((probe V).digit a zero) a w j) (y : NatObj V) :
      Uniform.output (binary V) U p a w Z v y ↔ OutputDigits U.D U.N p y r := by
    refine (uniform_output_iff U p a w Z v y reads ?_).trans (and_iff_right hv)
    by_cases e : s = ∅
    · rw [ite_eq_left (ha.1.2 e),ite_eq_left (ha.1.2 e),ha.reply_eq w v hv]
      rwa [ite_eq_left e,ite_eq_left e] at pub
    rw [ite_eq_right (mt ha.1.1 e),ite_eq_right (mt ha.1.1 e),ha.reply_eq w v hv]
    rwa [ite_eq_right e,ite_eq_right e] at pub
  constructor
  · obtain ⟨v,hv⟩ := ha.reply_number w
    exact ⟨v,u,(read v hv u).2 hu⟩
  intro v y out
  obtain ⟨q,b,side,τ,i,sec,rest⟩ := step y ((read v out.1 y).1 out)
  exact ⟨q,b,side,τ,i,(section_formula _ _ _ _).1 sec,rest⟩

end
end ReplaySteel.Internal.Numerals
