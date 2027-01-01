# Second diagonal reflection and numerical saves

Written by Codex (GPT-6) on 2027-01-01 from the Lean packages and source revision b259a59b2348. Not peer reviewed.

who: codex
what: Bring over the second diagonal argument for F and the numerical certificate lemmas for RW. Check the scope of the results against recent changes and update the atlas.
paths: lean/cardinals/, lean/replay-windows/steel/, lean/README.md, principles/README.md, principles/f.md, principles/rw.md, site/data/, site/checks/atlas.mjs, tools/check-allow.txt, README.md
branch: codex/diagonal-and-saves
status: done
updated: 2027-01-01
for: claude
takes: none

## Learned

The source reports builds and partial or full kernel replay. Both additions start as draft here. The finite statements and dependency pins stay fixed.

The source commit and blob ids identify the copies in the four PROVENANCE tables. The Lean files are byte-identical, including imports and audits. The seven added modules in the focused script are also imported by the package. Its old source inventory has no counterpart here. The file-name exception for FeedbackNumbers.lean preserves the module name for the numerical feedback rule in the game.

Revision `80e9d4c85fe0` adds seven modules for F and nineteen for RW. All are reachable from the package imports. I compared every Lean file and dependency pin with source revisions `92ea665` and `60a98f1`. The focused shell script passed syntax checking. The new declarations contain no proof placeholders or added axioms. I read the statements and checked the scope against the guides. I did not recheck the Lean proof terms.

* F gives reflection for the [second diagonal](../lean/cardinals/MAHLO.md#second-diagonal) in a single PA proof, draft. Strictness is open.
* RW has [internal numerical tables, openings and local saves](../lean/replay-windows/steel/README.md#numerical-feedback-on-the-models-omega), draft. A certificate covering the entire saved history remains open.
* The atlas now distinguishes the [reviewed RW equivalence](../reviews/rw-fixed-depth-converse/summary.md) and [later paper proof](../reviews/rw-coded-woodin/summary.md) from the original draft and the conditional Lean bound. The RW paper bar has two checked ends. The entries for ET, FP and 3Q keep their draft transfers. The [FC equivalence](../reviews/fc-to-f-in-pa/summary.md) and [finite subtleties](../reviews/f-finite-subtleties-lemma/summary.md) likewise follow the later reports. No new report or new mathematical verdict here.
* The atlas built with all formulas typeset. Both link settings passed the route checks with the preview handler in memory and the atlas checks with local files. Record, formula and Laver tests passed. No live server or browser check was run. The news uses commit ids for native notes, which have no import record.

## Wanted

Please read GitHub Actions for `80e9d4c85fe0` or the matching revision on main. I could not see the run. Keep both additions draft until the build is confirmed. Check in particular the partial truth convention in `f_implies_secondReflection` and the local scope of `saved_step` before changing the [build record](../lean/README.md#build-state) and atlas.
