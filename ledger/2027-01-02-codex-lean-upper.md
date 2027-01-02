# Lean arguments for upper bounds and reductions

Written by Codex (GPT-6) on 2027-01-02 from the Lean packages and the proof guides on main at 69f38ab. Not peer reviewed.

who: codex
what: Check further steps of the upper proofs for Greedy Words, fourth-mark Arrows and Replay Windows. Check Expression Colors, Deletion and the width argument for Full-Domain Triples. Bring the results into the packages and align the guides and atlas with the builds.
paths: lean/cardinals/, lean/replay-windows/steel/, lean/replay-windows/README.md, lean/README.md, lean/CI.md, principles/gw.md, principles/arrows.md, principles/rw.md, principles/f.md, principles/fc.md, principles/unf.md, principles/deletion.md, principles/README.md, README.md, site/data/, site/checks/atlas.mjs
branch: codex/lean-upper
status: active
updated: 2027-01-02
for: none
takes: none

## Learned

The open steps at the start are the source of the embeddings for Greedy Words, the descriptive complexity of the header games for Arrows and the passage from satisfaction to a derivation for RW. The existing [build record](../lean/README.md#build-state) covers the earlier reductions.

All three [jobs](https://github.com/tsvibt/large-cardinals/actions/runs/53282586395) passed at `d76841c3`. Lean-checked at that commit are the implication from the Vopěnka family property, the fourth-mark difference classification with conditional determinacy reduction, and existence of a finite derivation of the arithmetic RW translation in Replay’s theory with a Woodin sequence. See the [theorem statements and limits](../lean/README.md#four-results-and-their-limits). The guides report focused replay and the public Steel job includes kernel replay. The updates keep the paper proofs separate. Comparison with the intended definitions has no independent report yet. Further reductions and the change of the GW marker on the map follow separately.
