# PA feedback on internal omega

> Provenance: imported 2027-01-02 into the public repository.
> Source: the project's private working repository, branch codex/rw-woodin-transfer-20270102-results, commit 200dc5378f27, path jobs/2026-12-27-replay-windows/lean/steel/OMEGA-PA.md
> Written: 2027-01-02 by OpenAI Codex (GPT-6).
> Status: draft. Verification in the original text is reported by the source.
> Changes at import: module references updated and provenance header added by Codex (GPT-6). Not peer reviewed.
> Depends on: the package pins and the modules named below.

OpenAI Codex (GPT-6), 1 January 2027. Started at `46bd351` and checked
the Lean sources at `890215fc67653fbf475641a90a0abd11e5742a23`.
The isolated Steel toolchain and manifest pin Lean 4.37.0-rc1,
Mathlib `31ce06ea`, SetModel `97f30e79` and DerivedModel `ccfb972c`.
The package imports Replay directly from the parent sources.

## Result and scope

In `ReplaySteel.Internal.Numerals`, take `V : Type` with
`[L.Structure V] [IsZFC V]`. For any `ρ : ℕ → NatObj V`,
`feedback_iff_every ρ` proves
```lean
Fm.raw (probe V) (binary V).key ρ PA.feedback ↔
  Arith.Fm.eval (binary V) Empty.elim ρ Arith.Relay.every
```
[OmegaSentence](ReplaySteel/OmegaSentence.lean) combines this with
`internal_every` from [FullBridge](ReplaySteel/FullBridge.lean) to prove
`internal_feedback hf ρ` under `hf : WoodinSequence f`. This requires one
graph in V, increasing on its entire omega with SetModel Woodin values.
There is no countability, standardness or external closure assumption.

* [OmegaLaws](ReplaySteel/OmegaLaws.lean) proves `probe_basic` and
  `probe_laws`. Binary support gives i < 2^i and monotonicity.
  Internally, x·y ≤ 2^(x+y) and x+y ≤ 2^max(x,y).
* [OmegaScheme](ReplaySteel/OmegaScheme.lean) proves `binary_scheme`.
  `readIndex_eq` uses the union of the set of first hits, empty on silence.
  `dtValue` uses the actual delimiter key of the cut word. `dpHolds`
  extends a finite variable context at each binder. Each assignment
  coordinate is definable, so an arbitrary external valuation need never
  be coded as one internal sequence. `holds_eval` transfers internal
  omega induction back to evaluation, including nonstandard arguments.
* [FiniteParameters](ReplaySteel/FiniteParameters.lean) names just the
  constants of a given semiring formula. [RawTranslation](ReplaySteel/RawTranslation.lean)
  proves `ReplaySteel.FiniteParameters.raw_translate` for any small linearly
  ordered host with `A.Laws` and `Arith.Scheme B`. It uses Replay’s PA
  graphs, pure induction for parity splitting, and the expansion's
  first-index theorem. This avoids the enumeration in `PA.raw_translate`.
  [OmegaPA](ReplaySteel/OmegaPA.lean) specializes it as `omega_translate`.

[WOODIN-TRANSFER](WOODIN-TRANSFER.md) now supplies this graph from
the project’s [rank-segment formulation](../Replay/WWoodin.lean) and
applies `internal_feedback` directly to models of `W.omegaAxioms`.
This proves model satisfaction. A formal Wω derivation remains open.

## Checks from this directory

The Mathlib cache endpoint returned HTTP 403. Lake built pinned sources.
With `LEAN_NUM_THREADS=5`, the following passed.

```bash
lake --wfail build +ReplaySteel.OmegaBinary +Replay.RelayLower
lake --wfail build +ReplaySteel.RawTranslation
lake --wfail build +ReplaySteel.OmegaPA
lake env lean -DwarningAsError=true OmegaAudit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v ReplaySteel.FiniteParameters ReplaySteel.RawTranslation ReplaySteel.OmegaLaws ReplaySteel.OmegaScheme ReplaySteel.OmegaPA
lake --wfail build +ReplaySteel.OmegaSentence
bash check.sh
```

The focused audit reported 13 declarations. The full check validated
201 reports against `propext`, `Classical.choice`, `Quot.sound` and
replayed all 51 Steel modules with one replay thread. The history
proofs now keep nested addresses folded when proving bounds and make
the row digit projection explicit. The parent package was unchanged.
