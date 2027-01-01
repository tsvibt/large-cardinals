module
public import ReplaySteel.PolicyNumber
public import Replay.RelayFormula

@[expose] public section
/-! Numerical interfaces to opening a ticket and finishing a tail.
The remaining history and minimax certificate are still sets. -/
open FirstOrder FirstOrder.Language SetModel Replay.Host
namespace ReplaySteel.Internal.Numerals
open ReplaySteel.Internal.Finite
noncomputable section
variable {V : Type} [L.Structure V] [IsZFC V]

def game (d n G : NatObj V) : V := board n.val (entries d.val n.val G.val)

/-- Read the actual section subformula of the feedback test. -/
def SectionFormula (n G u p : NatObj V) : Prop :=
  Arith.Fm.eval (binary V) Empty.elim
    (fun i => match i with | 0 => p | 1 => u | 2 => G | _ => n)
    (Arith.Relay.sectionCode (.var 3) (.var 2) (.var 1) (.var 0))

theorem section_formula (n G u p : NatObj V) :
    SectionFormula n G u p ↔ Relay.sectionCode (binary V) n G u p := by
  rw [SectionFormula,Arith.Relay.eval_sectionCode]
  rfl

def OutputDigits (d n p u : NatObj V) (r : V) : Prop :=
  ∀ j : NatObj V, j < n → ((probe V).digit u j = true ↔
    Bit p.val (pair j.val (pack d.val j.val (app r j.val) ∅)))

theorem output_iff (d n G f p u : NatObj V) {r : V} (hr : r ∈ states d.val)
    (hs : SectionFormula n G f p) :
    OutputDigits d n p u r ↔ word n.val u.val =
      cut (output (app (game d n G) (word n.val f.val)) r) n.val := by
  have read (i : V) (hi : i ∈ n.val) :
      i ∈ cut (output (app (game d n G) (word n.val f.val)) r) n.val ↔
      Bit p.val (pair i (pack d.val i (app r i) ∅)) := by
    have oj := mem_omega_subset n.mem _ hi
    rw [cut,mem_sep,and_iff_right hi,output,mem_sep,and_iff_right oj]
    exact section_entry n G f p ⟨i,oj⟩ d hi hr ((section_formula _ _ _ _).1 hs)
  constructor
  · intro h
    apply SetModel.ext
    intro i
    by_cases hi : i ∈ n.val
    · rw [word,mem_sep,and_iff_right hi,read _ hi]
      let j : NatObj V := ⟨i,mem_omega_subset n.mem _ hi⟩
      exact (digit_true u j).symm.trans (h j hi)
    rw [word,mem_sep,cut,mem_sep]
    exact iff_of_false (fun t => hi t.1) (fun t => hi t.1)
  intro e j hj
  have eq := read j.val hj
  rw [← e,word,mem_sep,and_iff_right (show j.val ∈ n.val from hj)] at eq
  exact (digit_true u j).trans eq

/-- Each leaf supplies a numeral for the output, a new section evaluated
at that same numeral, and a policy selected after the output. -/
theorem finish_numbers (d n G f p : NatObj V) (k a l B t S R s m r : V)
    (hr : r ∈ states d.val) (hs : SectionFormula n G f p)
    (h : WinsTail n.val d.val (game d n G) (ctx (succ k) a l B t S R)
      (job s (app (game d n G) (word n.val f.val)) m ∅ r)) :
    ∃ u : NatObj V, OutputDigits d n p u r ∧
      ∀ v : NatObj V, OutputDigits d n p v r →
        ∃ (q b : NatObj V) (side σ c : V), SectionFormula n G v q ∧
          Legal n.val side σ ∧ PolicyCode n side σ b ∧ Inspect n.val R l a c ∧
          ReplaySteel.Internal.Finite.Wins n.val d.val (game d n G)
            (After n.val d.val (game d n G) k l B t S R s (word n.val v.val) side σ c) := by
  obtain ⟨side,σ,c,legal,check,win⟩ := (tail_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 h
  obtain ⟨u,hu,e⟩ := onto n.mem (w := cut (output (app (game d n G)
    (word n.val f.val)) r) n.val) (mem_power.2 fun _ t => by rw [cut,mem_sep] at t; exact t.1)
  refine ⟨⟨u,hu⟩,(output_iff _ _ _ _ _ _ hr hs).2 e,?_⟩
  intro v hv
  obtain ⟨q,hq⟩ := section_number n G v
  obtain ⟨b,hb⟩ := policy_number n side σ
  refine ⟨q,b,side,σ,c,(section_formula _ _ _ _).2 hq,legal,hb,check,?_⟩
  rwa [(output_iff _ _ _ _ _ _ hr hs).1 hv]

def OpeningNumbers (k n G : NatObj V) : Prop :=
  ∃ (p a : NatObj V) (s σ : V), SectionFormula n G zero p ∧
    Legal n.val s σ ∧ PolicyCode n s σ a ∧
    ∀ w v : NatObj V, (∀ j, j < n → (probe V).digit v j =
        (binary V).move ((probe V).digit a zero) a w j) →
      let P := app (game k n G) (word n.val zero.val)
      let B := put ∅ ∅ (ticket n.val k.val s σ P)
      WinsTail n.val k.val (game k n G) (ctx k.val k.val ∅ B ∅ ∅ ∅)
        (job s P ∅ k.val (publicPair s (word n.val v.val) (word n.val w.val)))

theorem opening_numbers (k n G : NatObj V) (hk : zero < k)
    (h : BoardWin k.val k.val n.val) : OpeningNumbers k n G := by
  obtain ⟨p,s,σ,hp,l,win,_⟩ := board_opening k n G h
  obtain ⟨a,ha⟩ := policy_number n s σ
  refine ⟨p,a,s,σ,(section_formula _ _ _ _).2 hp,l,ha,?_⟩
  intro w v hv
  have init : app (game k n G) (word n.val zero.val) =
      sectionAt (entries k.val n.val G.val) ∅ := by
    rw [game,board,app_lam (word_mem _ _)]
    exact congrArg _ (word_zero n)
  have play (x : V) (e : k.val = succ x) := by
    rw [e] at win
    exact (win_step _ _ _ _ _ _ _ _ _ _).1 win
  obtain ⟨x,_,e⟩ := (omega_cases k.mem).resolve_left (fun t => notMem_empty _
    (show zero.val ∈ (∅ : V) from t ▸ (show zero.val ∈ k.val from hk)))
  have z := (play x e).1 ∅ (mem_succ.2 (.inr rfl)) _ (word_mem n.val w.val)
  rw [last,ticket_play (word_mem _ _),← e] at z
  dsimp only
  rw [init,ha.reply_eq w v hv]
  exact z

theorem numerical_horizons {f : V} (hf : WoodinSequence f) (k : NatObj V) (hk : zero < k) :
    ∃ n : NatObj V, k < n ∧ ∀ G, OpeningNumbers k n G := by
  obtain ⟨n,hn,lt,h⟩ := board_horizons hf k.mem k.mem
  exact ⟨⟨n,hn⟩,lt,fun G => opening_numbers k _ G hk h⟩

end
end ReplaySteel.Internal.Numerals
