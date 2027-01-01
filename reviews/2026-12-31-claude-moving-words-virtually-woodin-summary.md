# Summary of two reports: Moving words and virtually Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-moving-words-virtually-woodin-a.md), [report b](2026-12-31-claude-moving-words-virtually-woodin-b.md) and the argument they read, [words.md](../results/woodin/partial-swaps/words.md), with the sections of [virtual.md](../results/woodin/partial-swaps/virtual.md) that it uses, at commit c18ea3377fb6. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: ZFC proves that Moving words, with its bound on the size of the alphabet, is equivalent to Con(T_fin), where T_fin is ZFC with the axiom "at least m virtually Woodin cardinals" for each standard m. Hence ZFC proves that Moving words is equivalent to P, the form of Partial Swaps for all m together.
verdict: holds as written

The verdict takes published results on trust: Proposition 4.4 and Theorem 4.5 of [Dimopoulos, Gitman and Nielsen](https://arxiv.org/pdf/2109.06079). It also uses sections 3 to 6 of virtual.md, whose main claims are [checked by a second reader](2026-12-31-claude-ps-virtually-woodin-summary.md) under the same assumption. No error and no gap stands. Five minor points stand, two of them only in part. They ask for added words, not for a changed argument.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 3 |

Both readers went through the whole argument for this claim in words.md, and through the parts of virtual.md that it uses. Report b read virtual.md less closely than words.md. The readers are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. One minor point is in both reports (a1 and b1). The others are in one report each.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The last day: "The question", the sentence on "by tomorrow"** (a1, b1). "With no deadline after day n" can be read as "an earlier kept neighbor is still needed, at any time". That reading is impossible for all large n, by the argument under "Controls and strength of the choices". The meaning is that words and requests which first become available on day n carry no requirement. The proofs use this meaning, and [the overview](../results/woodin/partial-swaps/README.md) says it clearly. Repair: say it in words.md too. The quotation on [the principle page](../principles/partial-swaps.md) has the same wording.
2. **Where the labels lie: "Upper bound", first paragraph** (a2), in part. The text does not say outright that the labels of a collection lie in the block of that collection. It follows, because the collections are listed block by block and counted below the right boundary of the block. Repair: add the clause.
3. **Two facts behind the critical point: "Upper bound", third paragraph** (b2), in part. The theorem gives one κ, and the proof needs such κ above any given bound and images below δ. The text refers to section 3 of virtual.md, which supplies both by adding a named ordinal and a tag for the ordinals below δ to the predicate. The list of predicates in words.md leaves these two out. Repair: add them to the list.
4. **How large n must be: "Lower bound", step 3** (b3). The pattern needs n to be at least the fixed number d of triples. The tag blocks must also lie before the last m blocks. Both hold for all large n, and the limit needs no more. Repair: one clause.
5. **The family assertion: "Lower bound", step 5** (a4). The formula for the pairs is displayed, but the whole assertion is only described. Repair: display it with its order of quantifiers. For all parameters and every bound there is u, such that for every t there are v and the endpoints of J.

## Points judged mistaken, or already met by the text

- **Labels used for no collection** (second half of a2). Report a says that the text does not give them the empty map. It says "Empty labels contribute nothing", and edges come only from the map at a label.
- **"Two images in L"** (a3). The sentences just before already restrict each row to pairs of letters of L. So "the row" in step 4 is the restricted row, and its images lie in L. The later steps use the restricted rows only. Functionality outside L is not claimed and not needed.

## What I checked again

I went through these steps by hand. I ran no program and did not open the cited paper.

- **The size bound.** The update for q_(l+1), and the estimates with P ≤ n^(18n), the exponent 24n and 24n ≤ 2^(3n).
- **Upper bound.** Labels are placed before any independent set is computed. The largest letter of an edge fixes its row. Records are chosen last, from the highest block down, so each fixed letter is below u or is a frozen letter of a higher block. Each finite piece is forced by one condition. Only consistency is used at the end.
- **Lower bound, steps 1 and 2.** The tests for equality, for "either of two equalities" and for an edge or an equality, with their witnesses. The head alone decides which word is earlier.
- **Steps 3 and 4.** The greedy equation on the letters of standard days, from independence and the deadline. Two offered images of one letter are equal, because the word for "x = x" has two separate argument slots. The record u is chosen before t.
- **Step 5.** The family is given by a formula in order, edges and points, and its labels are bounded. The constructions in sections 4 and 5 of virtual.md use the older test on triples only to build the queries and to name the family. Steps 1 to 4 replace both uses.

## Not checked by anyone here

- The proof of Theorem 4.5 in the published paper. Both readers looked up its statement.
- A complete list of transitions for one real formula. Both readers name the inherited coding as the main remaining doubt. They give about 90 and 88 percent for the equivalence.
- The equivalence of the five versions in [finite.md](../results/woodin/partial-swaps/finite.md), the version with one destination, and the relaxed cap. The section on one fixed graph and three of the controls were read by report a only. This verdict does not cover any of these.

## Status

The status of this claim goes from draft to **checked by a second reader**, assuming the published results named at the top. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it. Both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written". The argument also takes its way of placing labels and its order of choices from [families.md](../results/woodin/partial-swaps/families.md), which is a draft. words.md repeats these steps, and both readers checked them there.

- The header of words.md now names this claim with its own status. Everything else in the file stays draft.
- The same status is repeated on the [principle page](../principles/partial-swaps.md), in the [list of principles](../principles/README.md), on the [topic page](../results/woodin/README.md), on the page for [virtually Woodin cardinals](../definitions/virtually-woodin.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/measurable-woodin-and-others.md).
- The one-word entry for the whole file in `history/sources.tsv` stays "draft", because the file holds other claims too.
- Nothing under `site/` was changed, because the site is being rebuilt on another branch. A news item for the raised status is still to be written there.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits words.md can take the five points from here.
