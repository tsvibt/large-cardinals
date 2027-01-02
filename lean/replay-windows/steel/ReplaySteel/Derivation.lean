module
public import ReplaySteel.HilbertModel
public import ReplaySteel.OmegaInterpretation
public import ReplaySteel.WoodinTransfer

@[expose] public section
open Replay.Refutation Replay.Refutation.Hilbert ReplaySteel.Transfer
namespace ReplaySteel.Interpret

theorem consequence {D : Type} [Nonempty D] {R : D → D → Prop}
    (h : Models R W.omegaAxioms) (s : ℕ → D) : feedback.eval R s := by
  let str := structureOf R
  have := replay_zfc h
  exact (feedback_eval s (fun _ => Internal.Numerals.zero)).2 (feedback_of_replay h _)

/-- Target U in the same logical system used by the numerical tests. -/
theorem derivation :
    Proof (Sets.system Fol.Axiom [W.infinitelyMany]) Infer feedback :=
  Henkin.completeness (A := W.omegaAxioms) fun _ _ _ h => consequence h

theorem textbook :
    Proof (fun f => Fol.Textbook f ∨ W.omegaAxioms f) Infer feedback :=
  Fol.to_textbook derivation

/-- Finite proof lines with the actual arithmetic local rule. -/
theorem proof_lines :
    ∃ xs, Lines (rule (localRule (extend (Sets.base Fol.test [W.infinitelyMany])))
      Replay.Product.Family.natOps) xs ∧ feedback.code ∈ xs :=
  derives_iff.1 ((Sets.system_adequate Fol.adequate [W.infinitelyMany]).write derivation)

/-- Replay.Refutation.checkTape is specific to contradiction (last code 1).
Use the very same per-line Boolean test, ending at the code of feedback. -/
theorem proof_tape :
    ∃ s m n, readCell s m n = feedback.code ∧
      (List.range (n+1)).all (checkLine
        (localRule (extend (Sets.base Fol.test [W.infinitelyMany]))) s m) = true := by
  obtain ⟨xs,h,last⟩ := proof_lines
  obtain ⟨s,m,t⟩ := tape xs
  obtain ⟨n,hn,e⟩ := List.mem_iff_getElem.mp last
  have cell (i : ℕ) (hi : i < xs.length) : readCell s m i = xs[i] := (t i hi).mod_eq
  refine ⟨s,m,n,(cell n hn).trans e, List.all_eq_true.mpr ?_⟩
  intro i hi
  have l := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (List.mem_range.mp hi)) hn
  simp only [checkLine,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range,test_iff]
  rw [cell i l]
  rcases h i l with z|⟨j,k,hj,hk,r⟩
  · exact .inl z
  refine .inr ⟨j,hj,k,hk,?_⟩
  rw [cell j (hj.trans l),cell k (hk.trans l)]
  exact r

end ReplaySteel.Interpret
