module

public import Cardinals.FourthMark.Answers

/-! From a winning selection on limit rows to a policy for simultaneous search. -/

@[expose] public section
noncomputable section
namespace Cardinals.FourthMark.Series
open Filter

variable {k : ℕ} {s : Bool} (B : Series k s)

/-- A row without an infinite column only needs finite responses.
This implication therefore drops the default condition on such rows. -/
def Favorable := ∀ p : B.Query, B.Valid p →
  (∃ T, B.Fiber (B.path p) T ∧ Grows T) → ∃ V, B.Selected (B.path p) V

def Serves (x : Path) (S : B.Reply) :=
  ∀ p : B.Query, B.path p = x → B.Valid p →
    ¬Grows (B.trace p) ∨ Common fun a h i => Moving (B.fam i) s a h (p i) (S i)

/-- Choose the advancing stream by the limit row alone. -/
theorem service (win : B.Favorable) (x : Path) :
    ∃ S : B.Reply, B.Serves x S := by
  by_cases can : ∃ V, B.Selected x V
  · obtain ⟨V,sel⟩ := can
    obtain ⟨S,reply⟩ := sel.reply
    refine ⟨S,?_⟩
    intro p eq hp
    by_cases dom : Dominates (B.trace p) V
    · exact .inr (reply p eq dom)
    exact .inl fun g => dom (sel.2.2.2 _ (eq ▸ hp.fiber) g)
  refine ⟨B.base, fun p eq hp => .inl fun g => can ?_⟩
  rw [← eq]
  exact win p hp ⟨_,hp.fiber,g⟩

theorem policy_of_favorable (win : B.Favorable) : Nonempty B.Policy := by
  classical
  let S := fun x => Classical.choose (B.service win x)
  have spec (x : Path) : B.Serves x (S x) := Classical.choose_spec (B.service win x)
  have one (p : B.Query) : ∃ T : B.Reply, B.Valid p →
      (Common fun a h i => Stop a h (p i) (T i)) ∨
      (T = S (B.path p) ∧ Common fun a h i => Moving (B.fam i) s a h (p i) (T i)) := by
    by_cases hp : B.Valid p
    · rcases spec _ p rfl hp with g | move
      · obtain ⟨T,ht⟩ := stop_reply hp g
        exact ⟨T,fun _ => .inl ht⟩
      exact ⟨_,fun _ => .inr ⟨rfl,move⟩⟩
    exact ⟨B.base,fun e => (hp e).elim⟩
  let ans := fun p => Classical.choose (one p)
  refine ⟨⟨ans,?_,?_⟩⟩
  · intro p hp
    rcases Classical.choose_spec (one p) hp with stop | ⟨_,move⟩
    · exact stop.map fun _ _ _ t => .inl t
    · exact move.map fun _ _ _ t => .inr t
  · intro p q hp hq
    rcases Classical.choose_spec (one p) hp with stop | ⟨ep,_⟩
    · exact stop.map fun _ _ _ t _ adv _ => (t.not_advance adv).elim
    rcases Classical.choose_spec (one q) hq with stop | ⟨eq,_⟩
    · exact stop.map fun _ _ _ t _ _ adv => (t.not_advance adv).elim
    rcases U.em (fun i => (p i).1 = (q i).1) with same | diff
    · have e : ans p = ans q := ep.trans ((congrArg S (B.same_path same)).trans eq.symm)
      exact (common_const same).map fun _ _ i _ _ _ _ => congrFun e i
    · exact (common_const diff).map fun _ _ _ t he _ _ => (t he).elim

theorem success_of_favorable (win : B.Favorable) (rich : ∀ i, Rich (B.fam i)) :
    ∃ a h, k ≤ a ∧ a < h ∧ ∀ᶠ i in U, h ≤ B.dim i ∧
      ∃ D ∈ B.fam i, Pass 4 (B.fam i) D a h := by
  obtain ⟨A⟩ := B.policy_of_favorable win
  exact simultaneous_at A rich

end Cardinals.FourthMark.Series
