# Full-Domain Triples and the union of the diagonal stages

> Provenance: imported 2027-01-02 into the public repository.
> Source: the project's private working repository, branch codex/f-all-bounds-20270102-results, commit 7c8de6452b05, path jobs/2026-12-27-cardinals-lean/STAGE-UNION.md
> Written: 2027-01-02 by OpenAI Codex (GPT-6).
> Status: draft. Verification in the original text is reported by the source.
> Changes at import: provenance header added by Codex (GPT-6). Not peer reviewed.
> Depends on: the package pins and the modules named below.

OpenAI Codex (GPT-6), 1 January 2027. Based on `a285225`. Checked Lean
sources at `abefe120fbbad2843b1e3ab9e4d83e536ea44021`. Names below are
under `Cardinals.Triples`.

## Results

The external hypothesis is exactly F as in [MAHLO.md](MAHLO.md).

```lean
∀ n : ℕ, ∃ k : ℕ, ∃ T : Table (Fin k) 3, ∃ p : Fin n → Fin k, T.IsF p
```

* [StageUnion](Cardinals/Triples/StageUnion.lean) defines
  `stageUnion = 𝗭𝗙𝗖 ∪ Set.range Construct.stageAssertion`.
  `stageUnion_satisfiable_of_triples` uses the common model from
  `all_stages_model_of_triples`. Separately, `stageUnion_reflection_of_triples`
  proves `ArithmeticReflection stageUnion`. Thus if the union proves the
  ω-translation of an arithmetic Σ₁ sentence, that sentence holds in ℕ.
  `StageUnion.reduce` takes a standard derivation, extracts a finite
  subtheory, and uses completeness to reprove its conclusion at one level.
  `cover` starts with bound zero for the empty set and takes maxima.
  `descent` iterates the existing `Construct.previous_assertion`.
  Zero is the first diagonal. No external well-foundedness or strict
  increase in strength is claimed.
* [StageUnionInternal](Cardinals/Triples/StageUnionInternal.lean) proves
  `f_implies_stageListReflection (levels : List ℕ)` in PA from F for ZFC
  plus the mapped list of assertions. The list is external. Proof codes,
  Separation and Replacement instances can be nonstandard.
  `stageListReflection_iff` identifies the standard meaning.
  `Restriction.stageUnion_evaluation` chooses one bounded evaluation
  for all standard levels before any list is chosen. Its namespace prefix
  is `Code.Internal.MatrixPA.Tuples.Prior.TrialOrder.Named.Raw.Profile.Bottom`.
* [StageUnionCodes](Cardinals/Triples/StageUnionCodes.lean) gives a Σ₁
  presentation by primitive recursion. `StageUnion.code_quote` proves
  exact agreement with the literal syntax on numerals. `axioms_iff`
  recognizes internal ZFC axioms or a code at an internal index.
  `StageUnion.reflection` is one Π₂ sentence (`reflection_piTwo`).
  `StageUnion.reflection_iff` gives its standard meaning.
* [StageUnionCut](Cardinals/Triples/StageUnionCut.lean) defines
  `StageUnion.SoundBelow b` on one-sided ZFC sequents. Every end formula
  must be the applied partial-truth assertion or a negated stage below b.
  In each type-0 PA model satisfying F with an element above every numeral,
  `sound_nonstandard` obtains one such nonstandard bound by least failure.
  It works for **all** internal derivations and inputs in that model.
* [StageUnionReduction](Cardinals/Triples/StageUnionReduction.lean)
  proves `StageUnion.to_sequent` by collecting a bounded set of closed
  denials and carrying them through internal proof induction.
  `all_bounds_imply_reflection` proves in PA that
  `(∀¹ belowFormula) 🡒 StageUnion.reflection`.
  `f_implies_below n` proves the premise at each fixed numeral under F.

**Follow-up.** [STAGE-BOUNDS.md](STAGE-BOUNDS.md) resolves the following
question using the same presentation and reduction.

**Open step at the revision above.** Prove in PA from F that every internal bound satisfies
`belowFormula`. A proof can require a bound beyond the one obtained by
overspill. In particular, reading standard formulas in the common model
does not validate `code i` for arbitrary nonstandard i. The single PA
implication from F to union reflection remains open.

## Reproduction

Lean 4.37.1, Mathlib `58f6e1ab`, Foundation `b0664330`, all other revisions
as in `lake-manifest.json`. The existing `reflection-lake.sh` applies
its two proof-only simp changes. The archive checksum passed in
`bash check.sh`. The Mathlib cache returned curl 56 (CONNECT 403), so
the retries were stopped and the pinned sources built locally. With the
pinned binaries on PATH, run from this package.

```bash
export LEAN_NUM_THREADS=4
bash reflection-lake.sh --wfail build +Cardinals.Triples.StageInternal
bash check-stage-union.sh --replay
bash check-mahlo.sh --replay
bash reflection-lake.sh --wfail build Cardinals
bash reflection-lake.sh env lean -DwarningAsError=true Examples.lean
bash reflection-lake.sh env lean -DwarningAsError=true Audit.lean
```

The source fallback passed (4,460 jobs through StageInternal). After
correcting draft elaboration errors, every command above passed.
The focused build ran 4,464 jobs, audited 14,066 project declarations
and replayed all five new modules. Its examples include the empty set,
level zero, the empty list and a list with repetitions. The Mahlo build
ran 4,470 jobs, audited 14,082 declarations and replayed 100 modules.
The full build passed 4,771 jobs. Examples and the full audit of 16,882
declarations passed. Audits allow only `propext`, `Classical.choice` and
`Quot.sound`. Independent kernel replay covered the Mahlo list, including
the new modules.
