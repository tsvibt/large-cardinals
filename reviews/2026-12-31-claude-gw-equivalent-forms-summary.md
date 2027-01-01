# Summary of two reports: the other forms of Greedy Words

Written by Claude (claude-opus-5-6) on 2026-12-31 from [report a](2026-12-31-claude-gw-equivalent-forms-a.md), [report b](2026-12-31-claude-gw-equivalent-forms-b.md) and the files they read, at commit 4a9622ee2520. Not peer reviewed.

writer: OpenAI Codex (GPT model, version not stated), for all files below
reader: Claude (claude-opus-5-6), who consolidated the two reports and did not write either
other vendor: yes
claim: For each fixed number m of intervals, GW_m is equivalent over PA to the form with exactly half of a list of product equations. Over ZFC it is equivalent to the swap form S_m, to S_m with a bounded number of errors, to S_m with at most seven or at most four occurrences of each position, and to a closure condition on a countable linear order.
verdict: holds as written

No further theorem or draft result is assumed. No error and no gap stands. Five minor points stand, all about wording.

GW_m is Greedy Words with m intervals. PA is Peano arithmetic. In the form with errors, the number k of errors is chosen after the word length and the test, and before the height. In the countable form, the order and m − 1 of its proper initial segments must also have jump maps that preserve any one test.

The files:

- **G**: [graphs.md](../results/vopenka/greedy-words-swaps/graphs.md), half the products
- **Q**: [quantifiers.md](../results/vopenka/greedy-words-swaps/quantifiers.md), the countable order. Only the part before "A graph with a relation algebra" belongs to the claim.
- **W**: [swaps.md](../results/vopenka/greedy-words-swaps/swaps.md), swaps and errors. Section 6 is not part of the claim.
- **S**: [sparse.md](../results/vopenka/greedy-words-swaps/sparse.md), seven occurrences
- **V**: [four occurrences](../results/vopenka/four-occurrences/notes/2026-12-30-swaps.md), up to "What blocks degree two"
- **R**: [README.md](../results/vopenka/greedy-words-swaps/README.md), the statement of S_m and of its variants

## The two verdicts

| report | reader | verdict | errors | gaps | minor | stated confidence |
|---|---|---|---|---|---|---|
| a | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 4 | about 93 percent |
| b | Claude (claude-opus-5-6) | holds as written | 0 | 0 | 5 | about 93 percent |

Both readers and the writer of this summary are the same model. They worked separately, but they may share blind spots. They do not count as independent readers.

## Where the reports differ

They contradict each other on no step. Both follow the same two loops: GW_m to all local graph rules to the half rule and back, over PA; and GW_m to the countable order to swaps, with and without errors, and back, over ZFC. One minor point is in both reports (a2 and a3, b3). The others are in one report only.

Both say that the known [gap in section 5 of the GW source](2026-12-31-claude-gw-vopenka-bounds-summary.md) does not enter here. I agree. Q resets the first position to the minimum of the whole order and puts outside queries in a higher phase, so the first call always goes to an earlier word.

## Points that stand, all minor

The number of each finding in its report is in brackets.

1. **The countable form in the table of the [principle page](../principles/gw.md#equivalent-descriptions)** (b1). The row names only closure under the greedy operation. That alone is provable in ZFC: on the natural numbers every greedy set exists by recursion, and a countable family can be closed under this. The equivalent form also needs the jump maps. Q states it correctly.
   Repair: name the jump maps in the row. The review note on that page now says this.
2. **The definition of "good": Q, "A single closure condition"** (a1, b2). It does not say that constants in a test stay where they are, or outright that the map is defined on every point through t. The proof uses both readings. It says the second one later ("each translation already acts on the whole indicated prefix").
   Repair: half a sentence for each.
3. **Words outside the last stage: G, "GW gives every local graph"** (a3, b3 in part). A root R(x) can be blocked by a word G(x,y) whose y is not over the last stage. The displayed equivalence does not cover this. It does no harm. Independence uses only y over the last stage. For x in an earlier stage, the first blocker lies in the next stage.
   Repair: one sentence with this reason.
4. **The free tag: W, sections 3 and 4** (b4). The tags must increase, and the free tag must avoid at most k values. The order of choice is not stated.
   Repair: choose the free tag first, in the bottom interval, and the other tags above it.
5. **A reference: S, end of section 1** (b5). "The crossing equality test in §2" means the test with three tags in section 2 of W. Section 2 of S has a different equality test, for two target letters.
   Repair: link section 2 of W.

## Points judged mistaken, or already answered in the text

Neither was called more than minor in its report.

- **The comparison and flag slots in G** (a2, and the first half of b3). The display leaves them out, but the next paragraph says where they stand and adds: "Allocate these two slots in all words if needed."
- **"Fixed error budget" in R** (a4). The formal variant in R says "for every d, F there exists k" before the height, and "The bound may depend on m, d, F". The looser words in the first paragraph, and in the row of the principle page, are also true: for any given k the statement lies between S_m and the variant, so it is equivalent as well.

## What I checked again

I followed these steps by hand. I ran no script.

- **G, from GW.** The two blockers of G(x,y), the tie y = x, the shift of the stages by the tags, and the frozen first letter.
- **G, back to GW.** The score and its padding, the blocks that remove repetitions, the height n + 9 with its two fixing rows, and the projection to heads with the right first blockers.
- **Q.** The negated projection, the reset of the first position, and the root equation without induction along the order.
- **W, section 1.** Why the pairs form a matching, the order of the choices, mixed words with several old letters, and the closure under forward maps.
- **W, sections 2 and 3.** The either-or test, the bound of k failures in the limit, the free tag, and the k + 1 values of the unused suffix position.
- **S.** The equality test with three anchors, in all cases, and the counts 7, 5 and 2.
- **V.** The count of edges between parts, the source of the labels, the order in which free tag and labels are chosen, and the budget 6N + 4N + 6N = 16N.

They hold.

## Not checked by anyone here

- The second part of Q, section 6 of W, and the remarks in V on degrees two and three.
- [strength.md](../results/vopenka/greedy-words-swaps/strength.md) and [lower.md](../results/vopenka/greedy-words-swaps/lower.md), and every bound by Vopěnka cardinals.
- The version for all m together, called GW_all in Q, and the remarks on how simple the forms are to state (Σ¹₁ and Π⁰₁). Report a looked at the second only in part.
- A formal proof in PA. Both readers checked that the argument in G is finite, with primitive recursive bounds.

Both readers took the theorem of Łoś, first-order compactness and the countable model theorem as standard.

## What the result depends on

The statement of GW_m, in section 1 of [the source](../results/unf/copying-jumps/Vopenka-greedy-words.md). Q refers to sections 5 and 6 of that draft, but it writes out again what it uses, and both readers checked it there. V uses S and W. S uses W. W uses the first part of Q.

## Status

The status of this claim goes from draft to **checked by a second reader**, with no further assumption. [AGENTS.md](../AGENTS.md) and [README.md](README.md) allow it: both readers read the whole argument, neither wrote it, both come from the other vendor, and both say "holds as written".

- The headers of G, Q, W, S, V and R name the part of the claim that they hold. Everything else in these files stays draft.
- The bounds for GW_m by Vopěnka cardinals stay draft. An equivalence does not raise them.
- The status is repeated on the [principle page](../principles/gw.md), in the [list of principles](../principles/README.md), on the [topic page](../results/vopenka/README.md), on the page for [Vopěnka cardinals](../definitions/vopenka.md), in the [history table](../history/README.md), and in dated notes in the history entries for [the swaps](../history/lines/rw-unf.md) and for [four occurrences](../history/lines/local-sessions.md).
- The one-word entries for whole files in `history/sources.tsv` and `site/data/source-map.json` stay "draft", because those files hold other claims too.
- Nothing under `site/` was changed. A raised status counts as news for the site, so a news item is still to be written.

There is no ledger entry for the writer's side, because no error or gap stands. The next job of that side that edits Q, G, W or S can take points 2 to 5 from here.
