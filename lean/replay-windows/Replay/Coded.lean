module
public import Replay.Announcement
public import Replay.Duel

@[expose] public section

/-! A game is won by a set of numbers. Its payoff and all its opponents
live on the same cut. The definition of a win has no quantification over
external strategies, names, or finite tables. -/
set_option autoImplicit false
namespace Replay.Product.Family
open Upper Logic
noncomputable section
variable {d : ℕ} {G : Family d} {I : G.Tick → Prop}

def Payoff (f : Two) (h : Arithmetic G) (hc : G.Cut I)
    (nums : List (Subtype I)) (sets : List (Domain I)) (x y : Domain I) :=
  f.eval h hc nums (x :: y :: sets)

def DeterminedByCode (hc : G.Cut I) (P : Domain I → Domain I → Prop) : Prop :=
  ∃! b : Bool, ∃ c, TapeWins hc P b c

theorem named_winner (h : BinaryClosed G) (hc : G.Cut I) (p a : Name)
    (hw : Won (I := I) p (G.side a) (respond a))
    (P : Domain I → Domain I → Prop) (he : ∀ x y, Game p x y ↔ P x y) :
    ∃ c, TapeWins hc P (G.side a) c := by
  obtain ⟨c,hc'⟩ := represented_strategy h hc a
  have e := (hc' (G.side a) (silent I) (respond a (silent I))).mpr ⟨rfl,rfl⟩
  refine ⟨c,e.1,fun x y hxy => ?_⟩
  rw [((hc' _ _ _).mp hxy).2]
  have ha := hw.2 x
  simpa only [he] using ha

theorem payoff_winner (h : Arithmetic G) (hc : G.Cut I) (ht : HasTables G)
    (hb : BinaryClosed G) (det : ∀ p, ∃ a, Won (I := I) p (G.side a) (respond a))
    (f : Two) (hd : f.depth ≤ d) (nums : List (Subtype I)) (sets : List (Domain I)) :
    ∃ b c, TapeWins hc (Payoff f h hc nums sets) b c := by
  obtain ⟨p,hp⟩ := compile_game h hc ht f.payoff (by simpa using hd) (Two.pack I nums sets)
  obtain ⟨a,ha⟩ := det p
  exact ⟨_,named_winner hb hc p a ha _ fun x y =>
    (hp x y).trans (f.payoff_eval h hc nums sets x y)⟩

end
end Replay.Product.Family
