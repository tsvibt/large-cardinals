# Summary of two reports: Partial Swaps and virtually Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-ps-virtually-woodin-a.md), [report b](2026-12-31-claude-ps-virtually-woodin-b.md) and the argument they read, [virtual.md](../results/woodin/partial-swaps/virtual.md) and the section on 0♯ in [destinations.md](../results/woodin/partial-swaps/destinations.md#a-substantially-lower-upper-bound-for-the-uncapped-problem), at commit 955a9dd2d97b. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: For each m ≥ 1, ZFC with m virtually Woodin cardinals proves P_m, and ZFC proves that P_m implies Con(ZFC with m−1 virtually Woodin cardinals). Over ZFC, P (all P_m together) is equivalent to Con(T_fin), where T_fin has the axiom "at least m virtually Woodin cardinals" for each standard m. Separately, ZFC with 0♯ proves P.
verdict: holds as written

The verdict takes published theorems on trust: Proposition 4.4 and Theorem 4.5 of [Dimopoulos, Gitman and Nielsen](https://arxiv.org/pdf/2109.06079), and, for the 0♯ part only, Silver's theorem on indiscernibles. No error and no gap stands. Six minor points stand, one of them only in part. They ask for a better citation or for added sentences, not for a changed argument.

## The two verdicts

| report | reader | verdict | errors | gaps | minor |
|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 |

Both readers went through all of virtual.md and the 0♯ section. They are the same model from one vendor, and so is the writer of this summary. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Two minor points are in both reports. Points a1 and b4 concern the same definition, in different files. Report a alone has points 4 and 5 below, and report b alone has point 6.

Report b also asks whether the gap found in [Greedy Words](2026-12-31-claude-gw-vopenka-bounds-summary.md) occurs here. That gap comes from a parameter in the first position of a word, before the control letters. I agree with report b that it does not occur here. In section 4 every word starts with the control letters. They come from the first interval, are the same for all computations, and lie below every critical letter used. Parameters are ordinary data.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The citation for Silver's theorem: destinations.md, 0♯ section, second paragraph** (a3, b1). Both readers remember that Theorem 18.1 of Jech's chapter assumes a Ramsey cardinal, while the text assumes only 0♯. Neither could open the chapter, and I did not open it either. The facts used are standard under 0♯. Repair: cite the place that derives them from 0♯.
2. **"Consequently L has arbitrarily long finite sequences": destinations.md, 0♯ section, last paragraph** (a2, b2). The argument is given for an arbitrary δ that is an uncountable limit of uncountable cardinals. So the conclusion follows, but only ℵ_ω is named. Repair: say that it applies to ℵ_(ω·k) for every k ≥ 1.
3. **The definition of virtual extendibility: virtual.md, section 3, and two pages of this repository** (a1, b4). The notion needs one κ for all regular θ with κ < θ < δ, and the map must send κ above θ. virtual.md uses it in this sense in section 3 and proves it in this sense at the end of section 5, but never spells it out. The page [on virtually Woodin cardinals](../definitions/virtually-woodin.md) and the word list on [the principle page](../principles/partial-swaps.md) leave out the demand on the image of κ. Report a says that the cited paper gives a different name to the notion without it. Repair: state the definition in all three places.
4. **Extensionality: virtual.md, section 5, first bullet on the axioms** (a4). It is missing from the list. Section 4, step 2, states it for the coded membership relation, and the Power Set bullet uses it. Repair: name it in the list.
5. **Inverse closure: virtual.md, section 4, step 1, last sentence** (a5). The sentence speaks of every index below c, and its argument needs the index to be occupied by a pair. All indices are occupied, for this reason. Suppose r is not. Then no later index is, so all pairs are listed below r. Take a critical letter c above r. The pair (c, 0) has an index below r, hence below c. A map that covers c fixes that index and 0 but moves c, so one index would list two pairs. Repair: add this.
6. **The layout of a word: virtual.md, section 4, the item on heads with slots** (b3), in part. The text does not say that the extra arguments of a recursive relation sit in fixed data slots. [The note it adapts](../results/vopenka/greedy-words-swaps/swaps.md) says that arguments are reset to a canonical layout. Repair: copy that sentence.

## Points judged mistaken, in part

- **The unused stage slot** (part of b3). Report b says that the text does not say what the stage slot holds when a phase is not recursive, or that unused slots are reset. It does, in short form: the least control letter is used "for padding", and a transition prescribes all target slots except data that is explicitly free.
- **"The text has treated one δ"** (part of b2). It treats an arbitrary δ of the stated kind. ℵ_ω is an example. What remains is point 2.

## What I checked again

I went through these steps by hand. I did not read the cited paper.

- **Section 2.** The size bound. Partners of retained labels and letters are kept one stage later, up to the last stage that is tested.
- **Section 3.** The order of choices: the alphabet and all families first, then K, then the stages. The fixed letters from earlier stages are not moved. The collection of forced finite parts lies in the ground universe and has a label.
- **Section 4.** The tests for equality and for "either of two equalities". The order of the slots: a change of phase, a lower gate and a recursive call are each earlier exactly when they should be. The comparison test, ties included. The pairing step, with point 5. The coding step, where no new active letter repeats the members of an older one.
- **Section 5.** Power Set, where one partial map both moves the subset and fixes all possible members. The family is a set of the model. Density and the generic union. The passage from the ordinal statement to an elementary map, with one κ for all θ.
- **Section 6.** Only consistency is used, in both directions.
- **The 0♯ section.** The shift of the indiscernibles fixes the predicate, δ and everything below κ, and κ is chosen before the endpoint. The tree argument brings the map into a forcing extension of L.

## Not checked by anyone here

- The proof of Theorem 4.5 in the published paper. Both readers looked up the statement. Report b read the proof without refereeing it.
- Silver's theorem, and the chapter cited for it.
- A complete graph for one real formula. The coding by one graph is described in the text and not written out. Both readers call it the largest remaining risk or the most compressed part. Their programs tested only its parts.
- The version with few destinations and the separation remarks in destinations.md, the strengthening in section 6 of virtual.md, Moving words and the other variants. This verdict does not cover them.

## Status

The status of the four claims goes from draft to **checked by a second reader**, assuming the published theorems named at the top. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written". The argument uses no other result of this repository. The steps it adapts from older drafts are repeated in the text and were read there.

- The headers of virtual.md and destinations.md now name these claims with their own status. Everything else in the two files stays draft.
- The same status is repeated on the [principle page](../principles/partial-swaps.md), in the [list of principles](../principles/README.md), in the [glossary](../GLOSSARY.md), on the [topic page](../results/woodin/README.md), on the definition pages for [virtually Woodin cardinals](../definitions/virtually-woodin.md) and [0♯](../definitions/zero-sharp.md), in the [history table](../history/README.md), and in a dated note in the [history entry](../history/lines/measurable-woodin-and-others.md).
- The one-word entries for whole files in `history/sources.tsv` and `site/data/source-map.json` stay "draft", because the files hold other claims too.
- Moving words keeps its status. Its comparison with Partial Swaps goes through its own proof, which was not read here.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job that edits these files can take the six points from here.
