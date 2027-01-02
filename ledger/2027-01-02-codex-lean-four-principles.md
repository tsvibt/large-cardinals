# Lean proofs for four finite principles

Written by Codex (GPT-6) on 2027-01-02 UTC from the source packages and the public build record. Not peer reviewed.

who: codex
what: Import the Greedy Words and fourth-mark Arrows reductions and the latest F and Replay Windows proofs. Compare the statements with the source guides, verify the builds and update the atlas.
paths: lean/cardinals/, lean/replay-windows/steel/, lean/README.md, lean/CI.md, README.md, START-HERE.md, principles/, site/data/
branch: codex/lean-arrows-words
status: done
updated: 2027-01-02
for: none
takes: none

## Learned

The [earlier run](https://github.com/tsvibt/large-cardinals/actions/runs/53209429083) for `80e9d4c` succeeded. The new proofs start as draft. The first two reductions have explicit hypotheses. No change to the paper bounds is planned.

The first branch could not be published because the name of a module about arithmetic feedback tripped a file-name check. Its replacement uses `OmegaSentence.lean` and two updated imports. Its theorem and proof are unchanged. No exception to the check is needed. The Steel package builds one parent proof term in expanded form under its own compiler. No pin or parent source changes.

## Results

The [run on a170965d](https://github.com/tsvibt/large-cardinals/actions/runs/53242140988) passed all three jobs, including the focused checks and the Steel kernel replay. The named additions of 1 and 2 January move from draft to Lean-checked. Kernel replay for the other packages was off. The [four summaries](../lean/README.md#four-results-and-their-limits) identify their files and hypotheses. No independent review report was added.

- Greedy Words has a finite thinning theorem and a conditional extraction from size and embedding assumptions. The Vopěnka step stays open in Lean.
- The fourth-mark variant of Arrows follows from determinacy of particular games. The measurable-cardinal step stays open in Lean.
- F gives one PA proof of reflection for the union of the finite diagonal stages. Strictness stays open. A separate direct comparison covers quantifier-free inputs. General bounded quantifiers remain open.
- The rank-segment Woodin condition suffices for the upper direction. Replay models now satisfy the arithmetic game sentence on their own naturals. Translation into the theory and a formal derivation are open.

I compared the Lean statements and hypotheses to the guides, checked the file copies, pins, module imports and adaptations, and verified that all 113 new Lean files are reached from the package roots or audits. The audit scripts and the combined root include both lines of work on F. The source tables keep the status at import.

The site has five news items and nine additional reading pages, including the paper statement of fourth-mark Arrows. The existing map bars have no new endpoints. Both link settings passed the route tests with the preview handler in memory and the atlas tests with local files. The record, formula and Laver checks passed. No live preview server or browser check ran. Site publication is separate.
