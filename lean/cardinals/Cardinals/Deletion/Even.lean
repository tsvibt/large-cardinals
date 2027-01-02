module

public import Cardinals.Deletion.Transport
public import Cardinals.Deletion.Prune

/-! Retain good jumps at even domain depth. The endpoint *is* the label. -/

@[expose] public section

namespace Cardinals.Deletion.Family

def jumps (S : Family) (N : Nat) : System where
  point i := i ≤ N
  label f := f ≤ N ∧ Good S f ∧ depth S (d S f) % 2 = 0
  c := c S
  A := d S
  B f := f
  act := row S
  mul := row S

def color (S : Family) (x : Nat) := depth S x / 2

namespace Valid

variable {S : Family} {N f g : Nat}

theorem jump (V : Valid S N) (h : (jumps S N).label f) :
    (jumps S N).Jump f := by
  obtain ⟨hf, good, _⟩ := h
  have O := (V f hf).1
  have hd := Nat.le_trans O.size hf
  exact ⟨⟨Nat.le_trans O.cd hd, O.cd⟩, hd, peak S f,
    fun i _ => V.output hf i, fun _ _ _ j lt => O.strict lt j.2,
    fun _ _ lt => O.fix lt, good.2⟩

theorem copy (V : Valid S N) (e : (jumps S N).Eligible f g) :
    (jumps S N).Copy f g (row S f g) := by
  obtain ⟨⟨hf, _, _⟩, ⟨hg, good, even⟩, (lt : g < d S f)⟩ := e
  have dl := Nat.lt_of_le_of_lt (V g hg).1.size lt
  refine ⟨⟨V.output hf _, V.transport_good hf lt good, ?_⟩,
    V.transport_c hf lt, V.transport_d hf lt, rfl, fun i hi =>
      ((V f hf).2 g i lt (Nat.lt_of_le_of_lt hi.2 dl)).symm⟩
  rw [V.transport_d hf lt, V.transport_depth hf dl]
  exact even

theorem laws (V : Valid S N) : (jumps S N).Laws := by
  refine ⟨⟨N, fun _ h => h, fun _ h => h.1⟩, fun _ => V.jump, fun _ _ => V.copy,
    ?_, fun f _ e h => (V f e.1.1).1.fix h, ?_⟩
  · intro f g r e e' eq
    have O := (V f e.1.1).1
    change row S f g = row S f r at eq
    by_cases lt : g < r
    · have := O.strict lt (Nat.le_of_lt e'.2.2)
      omega
    by_cases gt : r < g
    · have := O.strict gt (Nat.le_of_lt e.2.2)
      omega
    omega
  · intro f g r fg gr
    have rg := Nat.lt_of_lt_of_le gr.2.2 (V g fg.2.1.1).1.size
    exact (V f fg.1.1).2 g r fg.2.2 (Nat.lt_trans rg fg.2.2)

/-- The terminal edge needs the parity guard. Proper evaluations preserve
the entire depth, including the proper evaluation used for product closure. -/
theorem invariant (V : Valid S N) : (jumps S N).Invariant (color S) := by
  rintro f ⟨hf, good, even⟩ i ⟨_, (hi : i ≤ d S f)⟩
  change depth S (row S f i) / 2 = depth S i / 2
  by_cases e : i = d S f
  · have a := Nat.lt_of_lt_of_le good.2 ((V f hf).1.bound _)
    rw [e, peak, depth_step a]
    omega
  rw [V.transport_depth hf (by omega : i < d S f)]

end Valid

end Cardinals.Deletion.Family
