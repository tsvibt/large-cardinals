# Report: The other forms of Greedy Words

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/vopenka/greedy-words-swaps/` (`graphs.md`, `quantifiers.md`, `swaps.md`, `sparse.md`, `README.md`) and `results/vopenka/four-occurrences/notes/2026-12-30-swaps.md` at commit 4a9622ee2520. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work and did not see the other reader's report
other vendor: yes
claim: for each fixed m, GW_m is equivalent over PA to the form with exactly half of a list of product equations. Over ZFC it is equivalent to the forms with swaps, with a fixed number of errors, with at most seven or at most four occurrences of each position, and to a closure condition on a countable order.
verdict: holds as written

Count: 0 errors, 0 gaps, 5 minor points. None of the minor points affects a proof.

## The claim as I understood it

Fix the number m of intervals. GW_m says: for every word length, pattern list and height n there is a finite witness. The claim is that each statement below holds exactly when GW_m holds.

1. **Half the products.** For all n, d and every nonempty set F of position triples there is a witness with the same kind of partial table. Two words are joined when exactly half of the triples in F are true products. An independent set K replaces the greedy scan. Proved in PA, by explicit changes of finite witnesses.
2. **Countable order, C_m.** There is a countable linear order with a countable family of relations. The family is closed under taking the greedy set of any graph given by a test. The whole order and m−1 proper initial segments are also "good": they carry jump maps that preserve any one test. The order need not be well-founded. Over ZFC.
3. **Swaps, S_m.** Letters name matchings of earlier letters. One conjunction of triple tests decides which words are joined. The same swaps move K. Over ZFC.
4. **Swaps with errors.** For every d and F there is one k that serves all heights n, with at most k wrong words in each displayed equivalence. Over ZFC.
5. **Sparse swaps.** S_m only for sets F in which every triple meets both words and each of the 2d positions occurs at most seven times, or at most four times. Over ZFC.

The order of quantifiers in item 4 matters: k is chosen before n. The text uses it in that order.

## What I read and what I did not

- **Read line by line:** `graphs.md`; the first part of `quantifiers.md`, up to "A graph with a relation algebra"; `swaps.md`, sections 1 to 5; `sparse.md`; the four-occurrences note up to "What blocks degree two"; the folder's `README.md`.
- **Read because the argument refers to it:** sections 1 to 6 of `results/unf/copying-jumps/Vopenka-greedy-words.md`. The argument uses the statement (section 1), the passage to standard stages and the word machine (section 5), and the pair index (section 6). `quantifiers.md` states the last two again with enough detail to be checked there.
- **Read for context only:** `principles/gw.md`, `checks.md`, and the source text of `check_swaps.py` and `graphs_check.py`. I did not run these scripts.
- **Not checked, and not part of the claim:** the relation algebra in the second part of `quantifiers.md`, `swaps.md` section 6 (what happens without outside parameters), the remarks on degrees two and three, `strength.md`, `lower.md`, and every bound by Vopěnka cardinals.
- **Cited theorems:** the steps read use only standard facts: ultraproducts, compactness, and countable models. I looked nothing up. No large cardinal theorem is used in the equivalences.

## Checked

### Half the products (PA)

- **From GW to any local graph.** The root R(x) is kept exactly when no kept G(x,y) is earlier. G(x,y) is kept exactly when E(x,y) holds, y < x, and R(y) is kept. The tie y = x is harmless because the root gate is the highest. The shift of stages by the number of tags works: every tag lies below each later critical maximum, and the frozen letter occurs only in position one.
- **The score.** With N = 2^s, each added weight 2N−1−t is at least N. So the total 2N−1 needs exactly one added test, and its index must equal the base score. The padding puts this target at exactly half. It cannot be reached when r moves x_1.
- **Removing repetitions.** A pair (u,v) contributes at most one success per copy. It reaches its maximum only if the block is constant. The loss otherwise is at least W+1, more than the W main triples can repay.
- **Going back to GW.** I checked the height n+9 index by index. The letter r comes from stage n+5 and fixes stage n+2. The product letter is in stage n+3. The letter u comes from stage n+8 and fixes stage n+5. Words over stage H−1 with the same head have the same status, because the score never reads the larger word's suffix. The projected scan keeps exactly B, with the right first blockers.
- **Base theory.** All steps are finite and explicit, with primitive recursive bounds. PA is enough. No infinite object enters.

### Countable order and GW_m (ZFC)

- **What closure gives.** I checked negated projection, Boolean closure, least points, uniqueness, and the joining of finitely many tests by low tags.
- **Pair index.** The recursion, its totality, and the unboundedness of p(r,q) in r are justified. They use least elements and jumps, and no outside induction along the order.
- **C_m gives GW_m.** The row at a letter reads only product triples with smaller first letter, so the copying law follows from the defining equation. The stages can be chosen in the stated order. In each interval the critical maximum comes last, and the last stage first receives the images of all tested letters.
- **GW_m gives C_m.** The root C(w) satisfies the greedy equation directly, so an ill-founded order does no harm. The query may hold an outside letter in position one. The first call resets that position to the minimum and lowers the phase, so the call is always to an earlier word. This text therefore does not have the gap about position one that an earlier report found in section 5 of the older source.
- **Sections.** Making disjoint copies indexed by parameters, and coding a parameter tuple by one letter, gives closure under sections with only one frozen letter.

### Swaps and errors (ZFC)

- **C_m gives the strong form.** A jump's moving block and its image are disjoint, so the pairs form a matching. Critical maxima are chosen for all sections with parameters from the previous stage. This covers words that mix several old letters with the prefix. Closing the last stage under the block maps is finite, because a strict path uses each map at most once. The recursion for the size bound is correct.
- **One conjunction of triples.** I checked equality, "either of two equalities", the conditional test and the chain by cases. They need only that the source tags are distinct and that swaps act on smaller letters.
- **Removing errors.** At most k words fail the full equation in the limit, since k+1 failures would all show at one standard stage. A tag value absent from those words protects the whole computation. The k+1 values of an unused suffix position protect each move. The moved word needs only the right format, and it has it because the tags are fixed.
- **Back to C_m.** Order is one of the preserved queries, so the swap is increasing on the prefix. The critical point is chosen before the endpoint, as C_m requires. Asking only that membership is carried forward is enough, because each query is paired with its negation.

### Seven and four occurrences (ZFC)

- **Crossing.** Every triple meets both words, also for an equality between two source letters. The three-way disjunction works because its three pairs meet two at a time and have no common element.
- **Seven.** The test for two target letters with anchors p < q < r is correct, also when the letters are themselves anchors. The count is at most 7 on a target position and at most 5 on a source anchor.
- **Four.** The counting proof is correct: at least 3t/2 edges are cut, at most (t+a)/2 of them can pass, and a ≤ t. The cuts of the complete graph on four vertices and of the prisms have size at least three. The labels from the last interval have disjoint supports that avoid all labels. They belong to an earlier stage, so every later move fixes them even when they lie above its interval. The label budget is 6N + 4N of 16N, and the ordinary demand does not depend on N.
- The other direction only drops instances, so it is immediate.

## Findings

All five are minor.

1. Place: `principles/gw.md`, "Equivalent descriptions", row "a countable order".
   Problem: minor. The row names only closure under the greedy operation. Closure alone is provable in ZFC. Take the natural numbers and close a countable family under greedy sets, which exist by recursion. The equivalent statement also needs the good segments with their jump maps. The result file states them.
   Repair: add "and the whole order and m−1 initial segments have jump maps preserving any one test".
2. Place: `quantifiers.md`, "A single closure condition", definition of good.
   Problem: minor. The text does not say outright that the increasing map is defined on **every** point up to t. The proofs use this, for example where a row must act on all of S.
   Repair: say "is the graph of an increasing map defined on all points through t".
3. Place: `graphs.md`, "GW gives every local graph".
   Problem: minor. The displayed word layout leaves out the comparison and flag slots, which the order test needs right after the gate. Also, a root can be blocked by a word G(x,y) whose y lies outside the last stage. The text does not mention this case. It does no harm: independence uses only y inside the last stage, and for x in an earlier stage the first blocker lies in the next stage.
   Repair: show the two slots, and add one sentence on outside blockers.
4. Place: `swaps.md`, sections 3 and 4, choice of tags.
   Problem: minor. The tags are an increasing tuple that includes the free tag, but the free tag must avoid at most k given values. The order of choice is not stated.
   Repair: choose the free tag first, in the bottom interval, and the other tags above it.
5. Place: `sparse.md`, section 1, last sentence of "Transition list".
   Problem: minor. "The crossing equality test in §2" reads as section 2 of the same file, whose test compares two target letters. What is meant is the test with three tags from section 2 of `swaps.md`.
   Repair: link that section.

## What I verified independently

I wrote a short script of my own (about four seconds, not kept in the repository). It found no failure in any of these checks.

- "Either of two equalities" and the crossing three-way disjunction, with all auxiliary letters searched, on 12 letters with random matchings and random tags: 3,600 and 60 cases.
- The equality test and the anchor copies of the seven-occurrence proof, on 4,000 random systems of matchings on 7 letters, for all anchors and all letters.
- The four-occurrence equality test, with exhaustive search for a non-constant solution: the complete graph on four vertices (15 random label systems), and the prisms on 6, 8 and 10 vertices (4 each).
- The label count of 10 uses per label and repetition, for g from 6 to 12.
- The root and gate machine against the direct greedy scan, for 300 random relations on 9 pairs, including relations true on ties and in the wrong direction.
- The score, on 40 random systems of increasing rows on 6 letters with up to two patterns. An accepted test was always a genuine match with different heads. Each genuine match was accepted when r fixes the head.

These checks cover the local steps only. The limit, compactness and stage arguments were checked by reading.

## What the result depends on

- The statement of GW_m in `results/unf/copying-jumps/Vopenka-greedy-words.md`, section 1. This is a definition.
- The standard-stage argument of section 5 and the pair index of section 6 there. That file is a draft with one known gap in section 5. The gap does not enter here, as explained above.
- The sparse forms depend on `swaps.md`, and `swaps.md` depends on the first part of `quantifiers.md`.
- Nothing here depends on a bound by Vopěnka cardinals.

## Confidence

About 93 percent that all the equivalences hold by these arguments. I am most sure of the PA part and of the local tests with triples.

Three places would change my mind, and a third reader should start there: a transition of the word machine that lets a correctly formatted word reach an unintended earlier word; a finite fragment in the compactness step that needs two pattern lists at once; or an exceptional word that carries the free tag in its slot.

I changed no proof, no principle page and no status.
