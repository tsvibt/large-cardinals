module
public import Replay.DecodeGame
public import Replay.Unfold

@[expose] public section

/-! Recover finite residual jobs and inspections from a standard
certificate. Numerical representatives need only agree below the horizon. -/
set_option autoImplicit false
namespace Replay.Host.Natural
noncomputable section

def rest (F : Format standardBinary) (p a w : ℕ) (zs : List ℕ) : Job (Word F.N) :=
  ⟨standard.digit a standard.ops.base, Format.turnAt zs.length, F.d - zs.length,
    fun us => (register (table F.d F.N p) (policy F.N a) (word F.N w)).out
      (zs.map (word F.N) ++ us)⟩

theorem rest_nil (F : Format standardBinary) (p a w : ℕ) :
    rest F p a w [] = register (table F.d F.N p) (policy F.N a) (word F.N w) := by
  rfl

theorem rest_next (F : Format standardBinary) (p a w : ℕ) (zs : List ℕ) (z : ℕ) :
    (rest F p a w zs).next (word F.N z) = rest F p a w (zs ++ [z]) := by
  simp [Job.next, rest, Format.turnAt, Nat.sub_sub]

theorem rest_output {F : Format standardBinary} {p a w : ℕ} {zs : List ℕ} {v u : ℕ}
    (hz : zs.length = F.d) (ho : F.output p a w zs v u) :
    (rest F p a w zs).row = ⟨standard.digit a standard.ops.base, word F.N u⟩ := by
  have he : (policy F.N a).reply (word F.N w) = word F.N v :=
    funext fun j => (policy_reply F.N a w j).trans (ho.1 j.val j.isLt).symm
  simp only [rest, Job.row, List.append_nil, register, policy_side, he]
  apply congrArg (Row.mk _)
  funext j
  refine Eq.trans ?_ (ho.2 j.val j.isLt).symm
  cases hb : standard.digit a standard.ops.base with
  | false =>
    simpa only [Bool.false_eq_true, ↓reduceIte, Binary.normalize_exact standard F.d zs hz]
      using! output_read F.d F.N p w v zs j
  | true =>
    simpa only [↓reduceIte, Binary.normalize_exact standard F.d zs hz]
      using! output_read F.d F.N p v w zs j

theorem inspect_of_check {F : Format standardBinary} {s : Record ℕ} {H : List (Row (Word F.N))}
    {t : ℕ} (rows : ∀ a u, F.row s.rows a u →
      (⟨standard.digit a standard.ops.base, word F.N u⟩ : Row (Word F.N)) ∈ H)
    (hc : Check H s.time t) : F.inspect s t := by
  refine ⟨hc.1, hc.2.1, fun a u hu => ?_⟩
  refine Iff.trans ?_ (hc.2.2 _ (rows a u hu))
  constructor
  · rintro ⟨j, hj, hj', he⟩
    exact ⟨⟨j, lt_of_lt_of_le hj' hc.2.1⟩, hj, hj', he⟩
  · rintro ⟨j, hj, hj', he⟩
    exact ⟨j.val, hj, hj', he⟩

end
end Replay.Host.Natural
