module

public import Cardinals.FourthMark.Projection

/-! Exact stops and projected advances from a selected limit column. -/

@[expose] public section
noncomputable section
namespace Cardinals.FourthMark
open Filter

variable {k n h : ℕ} {s : Bool}

theorem truncate_mem (C : Col k n) (le : k ≤ h) : through C.val h ∈ columns k n := by
  obtain ⟨sub,hit⟩ := Finset.mem_filter.mp C.property
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    ((Finset.filter_subset _ _).trans (Finset.mem_powerset.mp sub)),
    by rwa [through_twice _ le]⟩

theorem Mark.lift {S : Finset ℕ} {j : ℕ} (m : Mark 4 (through S h) j) : Mark 4 S j := by
  obtain ⟨hj,hm⟩ := m
  obtain ⟨mem,le⟩ := Finset.mem_filter.mp hj
  rw [through_twice _ (show j - 1 ≤ h by omega)] at hm
  exact ⟨mem,hm⟩

namespace Series
variable {B : Series k s}

/-- A fixed finite trace becomes a legal full column. Truncate the actual
query at a stabilization level, so even the exceptional dimensions get legal replies. -/
theorem stop_reply {p : B.Query} (valid : B.Valid p) (finite : ¬Grows (B.trace p)) :
    ∃ S : B.Reply, Common fun a h i => Stop a h (p i) (S i) := by
  obtain ⟨b,kb,stable⟩ := valid.fiber.stabilize finite
  refine ⟨fun i => ⟨through (p i).2.val b, truncate_mem (p i).2 kb⟩, ?_⟩
  apply Eventually.mono (eventually_ge_atTop b)
  intro a ba
  apply Eventually.mono (eventually_ge_atTop b)
  intro h bh
  apply ((B.col_eq p b).and (B.col_eq p h)).mono
  intro i t
  refine ⟨t.1.trans ((stable h bh).symm.trans t.2.symm), ?_⟩
  apply Finset.filter_eq_self.mpr
  intro z hz
  exact (Finset.mem_filter.mp hz).2.trans ba

def Dominates (T V : Trace) := ∀ h, LexLE (T h) (V h)

def Selected (B : Series k s) (x : Path) (V : Trace) :=
  B.Fiber x V ∧ Grows V ∧ (∃ l j, Mark 4 (V l) j ∧ j % 2 = winning s) ∧
  ∀ T, B.Fiber x T → Grows T → Dominates T V

/-- The representative stream is chosen before the query with that limit row.
One stream therefore suffices for all such queries. -/
theorem Selected.reply {x : Path} {V : Trace} (sel : B.Selected x V) :
    ∃ S : B.Reply, ∀ p : B.Query, B.path p = x → Dominates (B.trace p) V →
      Common fun a h i => Moving (B.fam i) s a h (p i) (S i) := by
  obtain ⟨mem,grows,⟨l,j,m,par⟩,_⟩ := sel
  obtain ⟨q,hq⟩ := mem.represent
  refine ⟨fun i => (q i).2, ?_⟩
  intro p eq dom
  apply Eventually.of_forall
  intro a
  obtain ⟨r,hr⟩ := grows a
  apply Eventually.mono (eventually_ge_atTop (max r l))
  intro h hh
  have size := lt_of_lt_of_le hr (Finset.card_le_card (mem.mono ((le_max_left r l).trans hh)))
  apply ((hq h).and ((B.row_eq p h).and (B.col_eq p h))).mono
  rintro i ⟨⟨src,near⟩,row,col⟩
  obtain ⟨rx,cx⟩ := near h le_rfl
  have mark : Mark 4 (through (q i).2.val l) j := by
    rw [(near l ((le_max_right r l).trans hh)).2]
    exact m
  refine ⟨?_,⟨(q i).1,src,agree_of_clip ?_⟩,j,mark.lift,par⟩
  · unfold Advance
    dsimp only
    rw [col,cx]
    exact ⟨dom h,size⟩
  · exact row.trans ((congrFun eq h).trans rx.symm)

end Series
end Cardinals.FourthMark
