# Summary of two reports: Common-Source Copies from a regressive ω-Erdős property

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-cs-erdos-upper-a.md), [report b](2026-12-31-claude-cs-erdos-upper-b.md) and the three files they read at commit 955a9dd2d97b: [source-exact.md](../results/supercompact/exact-and-cover/source-exact.md), [source-cover.md](../results/supercompact/exact-and-cover/source-cover.md) and [common-source.md](../results/supercompact/exact-and-cover/common-source.md). Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: ZFC with an inaccessible cardinal that has the regressive ω-Erdős property proves both the Exact and the Cover version of Common-Source Copies. This hypothesis lies below one measurable cardinal in consistency strength. Over PA, each version implies the matching original return-map principle.
verdict: holds as written

The verdict takes only standard facts on trust: the forcing theorems over countable transitive models, absoluteness of well-foundedness, and the partition and closure properties of normal measures. No error and no gap stands. Eight minor points stand. They ask for clearer sentences, not for a changed argument.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 6 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |

Both readers went through both proofs and the reduction in full. They are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Two minor points are in both reports (4 and 7 below). On the code of an incoming inverse they ask for different sentences about the same passage (2 and 5 below), and both are right.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **source-cover.md, section 1, "infinite strong limit cardinals"** (a1). The first infinite cardinal ω is one of these too, and the text does not say that the marks are uncountable. This does no harm. At most one point of the sequence could be ω, and indiscernibility then excludes it. Repair: start the closed unbounded set above ω.
2. **source-exact.md, section 3, last paragraph, "choose a name below a condition"** (a2). The condition must belong to the chosen generic filter, and the triples must use only conditions below it. Repair: say both. Such a condition exists by the truth lemma.
3. **source-exact.md, section 4, second consequence** (a3). The set of triples goes to the set of its pointwise images. To read off the graph one also needs that the second entries are fixed. They are, since they are at most max C, which is below h_n. Repair: add the clause.
4. **source-exact.md, section 5, "There is one final deletion"** (a4, b1). The deletion removes nothing. The pair (J(y), z) in the outgoing image has the same second entry z as its source pair (y, z). If z is not retained, both pairs are already dropped. Repair: say that the rule holds automatically, or drop the paragraph.
5. **source-exact.md, section 3, "at most |c+1| pairs when counted in its single-coordinate extension"** (b2). The sentence is true, but the bound on the code does not come from it. It comes from τ_c conditions for each source point, as the text says later. Repair: drop the first count.
6. **source-exact.md, section 4, the paragraph on permutations** (b3). The text does not say which generic filter reads the transformed codes. Repair: one sentence. The permuted filter contains j(s) and gives the same board. Reading j(name) there is the same as reading the permuted name in the actual filter.
7. **common-source.md, opening paragraph and "Decision"** (a5, b5). Both still say that the upper proof needs more than one supercompact cardinal, or ask whether one is enough. The two later notes replace this. Repair: a dated pointer at the top.
8. **common-source.md, "Reduction over PA", last paragraph** (b4). The original regularity rule has one more sentence, on values below the first mark. The reduction does not mention it. It follows at once, because the constant value is below min C, and C lies below all marks. Repair: half a sentence.

Finding a6 concerns the [principle page](../principles/cs.md), not the argument. The page said "strictly stronger in consistency strength" without the assumption that this needs, the consistency of ZFC with a measurable cardinal. The finding is right, and the page now states the assumption.

## Points judged mistaken

None.

## What I checked again

By hand. I did not write a program. Each reader did so separately for the small example and for the adjacent steps of the reduction, and reader a also for the finite cut of the Exact proof.

- **The virtual map (source-exact.md, section 3).** The source structure has size below k, one collapse coordinate makes it countable, and the tree argument gives a map there. The index of that coordinate is below the first target mark, so each inverse prefix is a letter of the board.
- **Transfer (section 4).** Both reports name this as the decisive step. The condition s is finite, so j(s) is a ground object even when s was chosen with knowledge of j and of the filter. Below a it is unchanged. Above, its levels are at least k, and a finite permutation moves it into the filter. The permutation acts on names only, so letters already chosen do not change. No lift of j is used.
- **Inverse letters under the outgoing copy.** The code has fewer than h_n triples. Its conditions and its second entries are below h_n. So its image is exactly the pointwise image of the graph.
- **The finite cut (section 5).** For ordinary letters, z is a demanded input of m exactly when x(z) is one of the copy. So the graph law holds at every retained point, also where the value is undefined. For the inverse letters I checked the awkward case: y is retained, because another copy also reaches it, and its source point z is not. The pair is then missing in the inverse and in its image, as it should be.
- **Cover (source-cover.md, sections 2 to 4).** The set Z has size at most τ and misses the interval from a up to k. The values of R lie below k. The restrictions of R are ground objects, so they are letters. The two rounds of adding points create no new point below the source top.
- **Below a measurable.** The normal ultrapower contains each witnessing sequence. So some smaller inaccessible cardinal has the property, and the rank at the measurable is a model that sees it.
- **The reduction over PA.** There are n+1 points from h_n to h_{2n}, and an adjacent step uses at most s+1 of them. So n−s common fillers exist, and both words are copies of one word over C.

## Not checked by anyone here

- The older upper bound in common-source.md, from a normal measure on highly supercompact cardinals, and the paper by Lubarsky and Perlmutter that it cites.
- The lower bound Con(T), which goes through [Strength.md](../results/supercompact/exact-and-cover/Strength.md) and a published proof by Friedman.
- Whether the hypothesis agrees with a published definition of an ω-Erdős cardinal. The proof writes its hypothesis out and uses only that.
- The alternative proof in [source-reflection.md](../results/supercompact/exact-and-cover/source-reflection.md).

## Status

These claims go from draft to **checked by a second reader**:

- an inaccessible cardinal with the regressive ω-Erdős property suffices for both versions of Common-Source Copies, so one measurable cardinal suffices;
- this hypothesis lies below one measurable cardinal in consistency strength, strictly so if ZFC with a measurable cardinal is consistent;
- over PA, each version implies the matching original return-map principle.

[AGENTS.md](../AGENTS.md) and [README.md](README.md) allow this. Both readers went through the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written". The three files use each other, and both readers read the parts that are used. From [Return-maps.md](../results/supercompact/exact-and-cover/Return-maps.md) the argument takes definitions only. No other result of this repository is used.

These claims stay **draft**: the older upper bound in common-source.md, and the lower bound Con(T).

The headers of the three files now carry the status. In common-source.md it covers the reduction only. The status is repeated on the [principle page](../principles/cs.md), in the [list of principles](../principles/README.md), on the [topic page](../results/supercompact/README.md), on the [page about the ω-Erdős property](../definitions/omega-erdos.md), in the [glossary](../GLOSSARY.md), in the [history table](../history/README.md) and in a dated note in the [history entry](../history/lines/rw-unf.md). In `history/sources.tsv` the entries for source-exact.md and source-cover.md are updated too. The entry for common-source.md stays "draft", because that file holds another claim. Nothing under `site/` was changed here, because the site is being rebuilt on another branch. The entries for source-exact.md and source-cover.md in `source-map.json`, and a news item, are still to be updated there.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits these files can take the eight points from here.
