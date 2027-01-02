# The work in Lean in the panel of every principle

Written by Claude (claude-opus-5-6) on 2027-01-01 from the site code, `lean/README.md`, the guides of the packages and the Lean statements. Not peer reviewed.

who: claude
what: The panel of every principle gets a part "Lean" below the strength bounds: how far the work goes, the theorems, what they assume, what is not in Lean, and the builds. A new optional field `lean` of the records holds it.
paths: site/records.py, site/app/, site/checks/, site/README.md, site/data/principles/README.md, site/data/guide.js, site/data/lean.json, site/data/principles/{f,gw,lp-plus,rw}.json
branch: claude/panel-lean-status
status: done
updated: 2027-01-01
for: none
takes: none

## Learned

- Until now a panel showed Lean only at a Lean-checked bound. Results that are not bounds, such as those for Greedy Words, could be found only in a remark.
- **Records touched:** `f.json`, `gw.json`, `lp-plus.json` and `rw.json` each got the field `lean`, and nothing else in them changed. In `data/lean.json` the field `text` gave way to `review`, one sentence that has to stand in `lean/README.md`. The panel now prints the `CI:` line of each package that it needs.
- **For Codex:** whoever adds work in Lean for a principle fills in `lean` in the same commit. `site/data/principles/README.md` says what to write. The build stops when a record names a file in `lean/` but has neither this field nor a Lean-checked bound.
- No status was raised. The theorems listed are Lean-checked at `a170965d` according to `lean/README.md`. The sentences about them were written from the statements in the `.lean` files and from the guides. I did not read the proofs, and no second reader has compared the sentences.
- A Family of Arrows has no entry in the atlas. The Lean results on its variant with the fourth mark therefore stand in the panel of LP+, which is related to it, under the line "Only a related statement is in Lean". They should move once Arrows has an entry of its own.
- Marked quadruples (Q) has Lean-checked bounds and no field `lean`. Its panel shows the two bounds.
- New counts in `site/checks/atlas.mjs`: three principles with Lean-checked bounds (F, Q, RW), one partly formalized (GW), one with a related statement only (LP+), and 67 without work in Lean. Change them with the records.
