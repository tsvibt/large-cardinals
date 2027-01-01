module
public import Replay.RelayUnfold
public import Replay.RelayBoard
public import Replay.ProjectGame

@[expose] public section

/-! Project an unfolded numerical feedback verdict to the finite game.
Each ticket and saved position in the finite history needs a numerical
witness. Codes of moves may be chosen separately on each play. -/
set_option autoImplicit false
namespace Replay.Host.Relay
open Natural (word word_onto policy table launch_decode)
open ProjectGame (Related Books Saves Rows row check tail)

variable {d n G k : ℕ} {s : Ledger ℕ ℕ} {win : Verdict ℕ ℕ}
  {L : List (Ticket (Word n))} {E : List (Job (Word n))} {H : List (Row (Word n))}

private theorem related (d n p a w : ℕ) :
    Related (word n) (standardBinary.launch standardInduction standardLaws n d p a w)
      (register (table d n p) (policy n a) (word n w)) :=
  ⟨rfl,rfl,rfl,launch_decode d n p a w⟩

/-- The book used for the challenge contains only old tickets.
The next ticket is supplied by the continuation. -/
private theorem play {C : Post (Word n)}
    (step : Unfolds standardBinary standardInduction standardLaws d n G win)
    (books : Books (word n) s.book L) (saves : Saves (word n) s.saved E) (good : win (k+1) s)
    (done : ∀ r S E', Saves (word n) (fun j => j ∈ S ∨ s.saved j) E' →
      Continue standardBinary standardInduction standardLaws d n G win k s r S →
      C (row (word n) r) E') : Play L E C := by
  have init : Saves (word n) (fun j => j ∈ ([] : List (Job ℕ)) ∨ s.saved j) E := by
    simpa only [List.not_mem_nil,false_or] using saves
  obtain ⟨older,replay⟩ := step k s good
  constructor
  · intro g hg v
    obtain ⟨f,hf,rel⟩ := books _ hg
    obtain ⟨w,rfl⟩ := word_onto n v
    rw [← (rel w).left]
    exact tail (word_onto n) done (rel w) init (older _ hf w)
  · intro I hI
    obtain ⟨J,hJ,rel⟩ := saves _ hI
    rw [← rel.left]
    exact tail (word_onto n) done rel init (replay _ hJ)

theorem project (step : Unfolds standardBinary standardInduction standardLaws d n G win)
    (books : Books (word n) s.book L) (saves : Saves (word n) s.saved E)
    (rows : Rows (word n) s.rows H) (good : win k s) :
    Feedback (board d n G) k s.time L E H := by
  induction k generalizing s L E H with
  | zero => trivial
  | succ k ih =>
    rw [Feedback]
    apply play step books saves good
    rintro r S E' nextS ⟨P,A,b,hs,insp,ok⟩
    refine ⟨policy n A,b,check (fun _ _ => rfl) rows insp,?_⟩
    let f := standardBinary.launch standardInduction standardLaws n d P A
    refine ih (s := s.push f r S b) ?_ nextS ?_ ok
    · intro g hg
      rcases List.mem_cons.mp hg with rfl|hg'
      · refine ⟨f,Or.inl rfl,?_⟩
        have link := related d n P A
        rw [section_eq d hs] at link
        exact link
      obtain ⟨g',hg',rel⟩ := books _ hg'
      exact ⟨g',Or.inr hg',rel⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu'
      · exact ⟨r,Or.inl rfl,rfl⟩
      obtain ⟨r',hr,rel⟩ := rows _ hu'
      exact ⟨r',Or.inr hr,rel⟩

/-- A valid certificate suffices at its own horizon and board code.
Neither a lower bound on the cap nor positivity of the budget is needed. -/
theorem sound {F : Format standardBinary} {G K V : ℕ} (hv : valid F G K V) :
    ∃ p, Feedback (board F.d F.N G) K K
      [register (sectionAt (board F.d F.N G) (zero F.N)) p] [] [] := by
  obtain ⟨P,A,hs,good⟩ := initial hv standardInduction standardLaws
  refine ⟨policy F.N A,?_⟩
  change sectionCode standardBinary F.N G 0 P at hs
  rw [← word_zero F.N,← section_eq F.d hs]
  refine project (unfolds hv standardInduction standardLaws) ?_ (by simp [Saves])
    (by simp [Rows]) good
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact ⟨_,rfl,related F.d F.N P A⟩

end Replay.Host.Relay
