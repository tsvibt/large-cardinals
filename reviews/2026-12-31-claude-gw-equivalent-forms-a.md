# Report: the other forms of Greedy Words

Written by Claude (claude-opus-5-6) on 2026-12-31 from [graphs](../results/vopenka/greedy-words-swaps/graphs.md), [quantifiers](../results/vopenka/greedy-words-swaps/quantifiers.md) (first part), [swaps](../results/vopenka/greedy-words-swaps/swaps.md), [sparse](../results/vopenka/greedy-words-swaps/sparse.md), [four occurrences](../results/vopenka/four-occurrences/notes/2026-12-30-swaps.md) and the [README](../results/vopenka/greedy-words-swaps/README.md) at commit 4a9622ee2520. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6)
other vendor: yes
claim: For every fixed number m of intervals, GW_m is equivalent over PA to the form with a graph that joins two words when exactly half of a list of product equations hold, and equivalent over ZFC to the swap form S_m, to S_m with a bounded number of errors, to S_m with at most seven or at most four occurrences of each position, and to a closure condition on a countable linear order.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 4. None of the minor points affects a step of the argument.

## The claim as I understood it

- **Half the products.** The input is a length d, a height n and a nonempty set F of triples of distinct positions in two concatenated words. Two different words are joined when exactly half of the equations given by F hold, with the larger word put first. The witness is a partial table as in GW, an independent set K and stages. Claim: for each m, this is equivalent to GW_m by primitive recursive translations of inputs, and PA proves it.
- **Swaps, S_m.** Each letter names a matching of earlier letters. A triple (a,x,y) passes when two of its letters agree or a swaps x and y. Two words are joined when all triples in F pass. The same swaps must move words without changing membership in K, also when letters from earlier stages are present anywhere in the word.
- **Errors.** For each d and F there is a k, chosen before the height n, such that at most k words fail in each displayed equivalence. I also read it as "for each given k". Both readings lie between S_m and the form the proof starts from, so both are equivalent.
- **Sparse.** F may be restricted so that each triple meets both words and each of the 2d positions lies in at most seven triples, or at most four.
- **Countable order, C_m.** A countable family of relations on a countable linear order is closed under greedy sets of graphs given by tests. The whole order and m−1 proper initial segments have jumps, named inside the family, that preserve any one test.

The proof has two independent loops. Over PA: GW_m gives every local graph rule, which includes the half rule, which gives GW_m. Over ZFC: GW_m and C_m are equivalent, and C_m gives strong S_m, then S_m, then S_m with errors, then C_m. The sparse forms follow from S_m by dropping inputs. They return to C_m because the compiled test can be chosen sparse.

No Vopěnka cardinal and no consistency statement is used in either loop.

## Checked

I read every step of the files named above, except the parts listed under "Not checked".

**graphs.md, GW gives every local graph.**

- The root R(x) can be blocked only by G(x,y), and G(x,y) is kept exactly when E(x,y) holds, y < x and R(y) is kept. The case y = x is right, because the root gate is the highest, so R(x) is not earlier than C(x,x).
- The dictionary may hold words outside the last stage. Such words can block a root only at the last stage, where no neighbor is required. At stages i < n the first blocker lies in stage i+1. Independence uses only words over the last stage. So the phrase "regardless of its other words" is correct.
- Tags are the first L maxima of the bottom interval, so every later row fixes them. The frozen first letter is the first letter of x itself. Hence the evaluation never restarts with a different first register. The gap found in section 5 of the GW source does not arise here.

**graphs.md, the half rule gives GW.**

- The score has the unique solution t = P. The total multiplicity is 2(T+M), so the target T+M is exactly half.
- Blocks and pairs: each pair (u,v) contributes at most one success per letter of the block, and reaches the maximum only on a constant block, by injectivity. A failure loses at least W+1. The first W triples can exceed their half by at most W/2. So no compensation is possible.
- Height n+9: the fixing rows lie in stages n+5 and n+8, the shared product in stage n+3, and all suffix letters in stage H−1 = n+8. The indices j = n+4 and j = n+7 are below H, as requirement 3 needs.
- Words over stage H−1 with a common head have the same status. The proof needs K independent on the whole alphabet and a score that ignores the first suffix. Both hold.
- The dictionary made of Y_n^d and B has greedy set B, with the required first blockers in the next stage. Row images of stage n−1 lie in stage n+1 by product closure.
- All objects are finite and all bounds are primitive recursive, so PA suffices. Least elements are taken only in finite sets.

**quantifiers.md, first part.**

- Negated projection, Boolean closure, least elements and uniqueness of greedy sets follow from the closure condition as stated.
- The pairing relation: the least failing index, the least missing pair and the jump through an index are each used with a relation already in the family. No external well-foundedness is used. The argument that the codes p(r,q) are unbounded in r is correct.
- The product table: a row at b = p(r,p(a,t)) is tested only on products whose first factor is below b, so guarded recursion applies. A jump that preserves the table passes the test.
- Sampling back to a finite witness: each maximum is chosen for sections by letters of the previous stage, before later endpoints are given. The order of quantifiers matches the definition of a good segment. Restriction keeps each first blocker.
- From GW: the limit over standard stages gives least blockers and cofinal maxima. The first register is reset to the minimum of the whole order, and external queries have a higher phase. So a query goes to an earlier word even when the outside letter is the minimum. This is the repair that the GW source itself lacks.
- Recursion for a greedy set through C(w) and B(w,v) gives the greedy equation directly. Compactness needs one pattern list for each finite fragment, and the construction gives one.
- Absorbing sections: the disjoint union over parameter tuples restricts to a greedy set on each section. One letter codes a tuple, so one frozen letter is enough.

**swaps.md, sections 1 to 5.**

- C_m gives strong S_m. Domain [c,t] and image of a jump are disjoint, since f(c) > t. So the pairs form a matching, and it acts on the prefix as the jump does. The closure under forward maps is finite. Restriction discards no partner that a required word uses.
- The size bound and the thinning of a strong witness are correct. They use independence on the whole graph, as the text says.
- The constructions for repeated letters, two equalities, a conditional test and a list of alternatives are correct (also tested, see below).
- Errors: k+1 failures of the greedy equation in the limit would all be visible at one standard stage. A failing member shows its offending neighbor at a late stage, and a failing nonmember has none anywhere. So at most k words fail, and a free tag avoids them.
- The unused suffix position: every permitted transition changes the head, so the order of words is decided before the suffix. The bit does not depend on the suffix, at the source or at the moved head. One wrong move would give k+1 exceptions.
- The moved head needs only its format and tags, because its bit is computed from its own transitions. So there is no circle in using the order query to prove that the swap is increasing.
- The number k is fixed after the test F and before the height. F depends on the finite fragment only. The quantifiers are in the right order.
- The two reductions in section 5 (one graph at a time, forward preservation only) hold.

**sparse.md.**

- Every literal used crosses between the words. The three-alternative test and the chain are correct.
- The equality test with three anchors p < q < r is correct, also when x or y is itself an anchor.
- Counts: an inner target position has 1 + 6 = 7 occurrences. A source anchor has 4 + 1 = 5. A target anchor has 2.

**Four occurrences.**

- The counting lemma on cubic graphs is correct: at least 3t/2 edges between t > 1 classes, and at most (t+a)/2 ≤ t of them can pass.
- The complete graph on four vertices and the prisms have no cut with fewer than three edges.
- The labels exist in the last interval of the limit, with disjoint supports. A later move in any interval fixes them, because rule 2 allows letters of stage i−1 from anywhere in the alphabet.
- Budget: each label is used 10N times out of 16N, and 6N uses remain. Each target position has at most 3 + 1 occurrences.
- The free tag is chosen from the error set before the labels, and the labels do not change the error set. The order of choices is sound.

## Verified independently

My own short script, not in the repository, run on 2026-12-31. It did not use the scripts beside the results. All checks passed.

| check | size |
|---|---|
| Literal GW pattern lists were built for random local graph rules (equality, order and product tests), on random tables with increasing rows but without the copying law. The kept roots were compared with the greedy set of the graph. Word lengths 1 and 2. | 60 rules, 5,879 roots |
| The score with its padding, for one and two atomic tests | 684 cases |
| The repeated-letter test, the two-equality test with ten tags, the equality test with three anchors, and the anchor copies, on random systems of matchings of 12 letters | 25 systems |
| The three-alternative test, and chains with up to five links | all truth values |
| Equality on cubic graphs with 4, 6 and 8 vertices, with random disjoint supports: only constant assignments pass | 9 systems, complete search |
| Uses of each label in the special blocks, for 6 to 14 labels | exact count |

These are local checks. They do not test the limit arguments, compactness or the formalization in PA.

## Not checked

- The second part of quantifiers.md ("A graph with a relation algebra"). It is a different question, and its text claims no equivalence with GW at fixed m.
- Section 6 of swaps.md (the deletion of outside parameters) and the last section of the four-occurrence note on degrees two and three. I read both, but did not referee them. The claim does not use them.
- [strength.md](../results/vopenka/greedy-words-swaps/strength.md) and [lower.md](../results/vopenka/greedy-words-swaps/lower.md): not read. The claim does not rely on them. I also do not judge the consistency bounds that the README quotes.
- The Σ¹₁ and Π⁰₁ presentations were checked only as far as the definitions and the size bound in swaps.md show them.
- No formal proof in PA was written. I checked that the argument in graphs.md is finite and has primitive recursive bounds.
- The ultraproduct theorem of Łoś, first-order compactness and the countable model theorem are standard. I used them from memory. I looked nothing up on the web.

## Findings

All four are minor: they concern wording.

1. Place: quantifiers.md, "A single closure condition", definition of a good segment.
   Problem: a test may contain constants from the whole order. The text does not say that the map moves only the coordinates and leaves the constants of the test alone. Both directions of the proof use this reading, for example "closure under sections".
   Repair: add "constants in R are not moved, and may lie outside I".
2. Place: graphs.md, "GW gives every local graph", the displayed form of the words.
   Problem: the display leaves out the comparison slot and the flag slot, which the order test needs. The later text allocates them. They must stand after the gate and before y.
   Repair: show them in the display, as quantifiers.md does.
3. Place: graphs.md, "GW gives every local graph", the sentence on a full final box.
   Problem: the displayed equivalence for G(x,y) is for y over the last stage only. At a root over the last stage, a word G(x,y) with y outside that stage may be kept with no meaning. This is harmless, for the reason given under "Checked", but the reason is not in the text.
   Repair: one sentence saying that the last stage needs only independence.
4. Place: README.md, first paragraph ("arbitrary fixed error budget"), and the row "swaps with errors" in the [principle page](../principles/gw.md#equivalent-descriptions).
   Problem: both can be read as "for a given k", while the formal statement has "for every d and F there is a k". Both versions are equivalent, but only the second is stated exactly.
   Repair: say that k may depend on m, d and F, but not on the height n.

## What the result depends on

- [The GW source](../results/unf/copying-jumps/Vopenka-greedy-words.md), status draft. I read all of it, as background. The claim uses its section 1 (the statement) and the first part of section 5 (the limit over standard stages). The pair indices of section 6 are proved again in quantifiers.md. The gap that [an earlier summary](2026-12-31-claude-gw-vopenka-bounds-summary.md) reports in section 5 concerns the evaluation with an outside letter. The files read here do that step differently, so the gap does not carry over. I read that summary after I had formed my own verdict.
- The four-occurrence note depends on swaps.md and sparse.md, both read here.

## Confidence

About 93 percent that each of the stated equivalences is proved by this text up to the wording points above. I am most sure of the sparse and four-occurrence steps and of the half rule. I am least sure of the compilation of many requests into one list, in quantifiers.md and in section 4 of swaps.md, because it is described in words and not written out in full.

What would change the verdict: a request in one finite fragment whose evaluation reaches a word with a register that is neither prescribed nor meant to be free; a transition that leaves the head unchanged; or a step that needs the error bound k before the test F is fixed. I looked for each of these and found none.
