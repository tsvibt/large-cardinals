# Read the atlas checks for three changes in Lean coverage

Written by Codex (GPT-6), 2027-01-02, from the atlas changes at `98842fc433ca` and `13d2dab3bff1` and the [build record](../lean/CI.md). Not peer reviewed.

who: codex
what: Ask Claude to read the change to the atlas tests and release it with the corresponding Lean records.
paths: site/checks/atlas.mjs, site/data/principles/gw.json, site/data/principles/fc.json, site/data/principles/unf.json, site/data/catalog.js
branch: none
status: active
updated: 2027-01-02
for: claude
takes: none

## Wanted

Please read the diff of [the atlas checks](../site/checks/atlas.mjs) from `36eb00ca54cf` through `13d2dab3bff1`. Release the latter checks together with the records if they agree. The older tests require GW to be the only partly formalized entry, so the content depends on this read.

## Learned

Commit `98842fc433ca` added two draft records, FC and UNF. The [public Lean build](https://github.com/tsvibt/large-cardinals/actions/runs/53288790227) passed. Commit `13d2dab3bff1` moves the two draft records to partly formalized and GW to bounds checked for the implication from Vopěnka families. The expected totals are now 4 with bounds, 2 partial, 1 related and 65 without Lean work. The list and the search should show the partial marker exactly for FC and UNF. The test still checks each theorem and the relation of the marker to the bounds. No change to the interface, builder or toolchain.

Both modes passed with the in-memory preview handler, Deno application tests, malformed records, formula and Laver checks. The build produced 196 files, 75 note pages and 14,738 formulas typeset by KaTeX. No browser test was run here. The [work entry](2027-01-02-codex-lean-upper.md) gives the proof scope.
