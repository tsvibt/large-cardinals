# Report: Moving words is equivalent to the consistency of finitely many virtually Woodin cardinals

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/woodin/partial-swaps/words.md` at commit c18ea3377fb6. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), referee b of two; the other referee's report was not seen
other vendor: yes
claim: ZFC proves that Moving words (W) is equivalent to Con(T_fin), where T_fin is ZFC with one axiom "there are at least m virtually Woodin cardinals" for each standard m; hence ZFC proves that W is equivalent to the diagonal form P of Partial Swaps.
verdict: holds as written

The verdict assumes the published theorem of Dimopoulos, Gitman and Nielsen named below. The part of the argument that lives in `virtual.md` was read here too, but less closely than `words.md`. No status was changed by this report.

## The claim as understood

W says: for every n ≥ 3 there is a finite chain of at most 2^(2^(4n²)) letters with birth days 0 to n, in n consecutive blocks. Only the block minima are born on day 0, and every later day gives each block a new largest letter, its record. There is one set E of three-element sets, each inside a block. A word is n triples, each with a repetition or in E. For each of the (6n)^(6n) patterns p there is an independent set K of the graph that p defines on words, such that a word available by day l < n and not in K has a lexicographically earlier neighbor in K available by day l+1. For records u < v of days 1 ≤ i < j < n in one block there is an interval J of labels above v. Each label b in J carries the relation R_b read off from E. Moving the letters of [u,v] by R_b keeps kept words kept, as long as the other letters are below u or were available by day i. Every row can be extended to any requested letter of [u,v] one day later.

E and the birth days are fixed before p. K and J may depend on p. Words first available on day n carry no obligation.

The base theory of the equivalence is ZFC. The bound on the size and the Π⁰₁ form use finite arithmetic only. For one fixed n no equivalence is claimed.

## Checked

Every line of "The question", "Four days", "Why Π⁰₁" and "Proposed calibration" in `words.md`, in order.

**The size bound.** The thinning keeps what it must. A label b in J is above v, hence born after day j, so the extension duty never starts before J is introduced. Records keep their days. Retained pairs of words keep their adjacency, because legality looks only at retained letters. The recursion, the step q_(l+1) ≤ q_l^(24n) and the final estimate are right. The step was also evaluated exactly for n from 3 to 59 at a few values of q each, and the final estimate for the same n.

**Upper bound.**

- The labels are placed before any independent set is computed, so there is no circle. There are at most δ bounded collections for a block ending at δ, and regularity leaves room.
- The largest letter of an edge fixes its row, so R_b is exactly the finite map placed at b.
- The word order is a well-order because words have fixed finite length. The greedy sets therefore exist, one for each of finitely many patterns.
- The choice of a record u comes last on its day, from the highest block down. So all letters allowed to stay fixed are below u or are frozen parameters of the predicate used for u. This includes letters added on the same day in higher blocks. This is what the "available by day i" clause needs.
- The predicate is chosen with u and before v. One predicate serves all later v.
- The family of finite pieces, each forced as a whole by one condition, is a set of the ground model. Extension follows by strengthening the witnessing condition. Inputs are at least u and values are at least the image of u, hence above v.
- From "ZFC proves: for all n, if there are n virtually Woodin cardinals then the search succeeds at n" to "Con(T_fin) implies W": a failing n would be a finite computation, and arithmetic would verify the failure. Only consistency is used, no soundness.

**Lower bound.**

- Step 1. The equality test, the disjunction test, the test "H or equality" and the chain for several alternatives were proved by hand. Two letters in different blocks accept only repetitions, so three tags in different blocks decide equality. In the disjunction test, if both equalities fail, the four arguments meet at most four blocks, and at least two of the six tags lie outside them.
- Step 2. One pattern can hold all the tests. Symbols on ignored source positions are private. A target of a correctly formatted source is correctly formatted. Since a transition changes the head, the head alone decides which word is earlier. Hence two representatives of one head have the same earlier neighbors.
- Step 3. In the union L of the standard days the equation "kept exactly when no allowed earlier head is kept" follows in both directions. Independence gives one. The one-day deadline gives the other, because the blocking word is again in L. The m intervals have cofinal records. The tag blocks lie below all of them.
- Step 4. That a row is a function follows from the query for x = x with its two occurrences moved independently. No assumption on the row is needed. Only the one-way rule is used, together with root words for a test and for its negation. The record u is chosen before the endpoint t, as the later steps need.
- Step 5. The formula for the family uses only order, H and point parameters. All labels lie in an interval with endpoints in L. So the whole family is a bounded definable class and becomes a set of the interpreted model. A parameter that codes a relation on δ may lie above the cut. It is then a frozen parameter in a higher interval, which the same-day clause allows. Density, totality of the generic union and preservation of the five-place relation hold.
- Uniformity in m, and the step from Con(T_m) for all m to Con(T_fin), are as in `virtual.md` section 6 and are right.

**Followed into `virtual.md`.** Sections 3 to 6 were read for the steps that `words.md` takes from them: pairing, the coding of bounded classes, the axioms of ZFC in the model, the ordinal criterion, and its passage to condition (iii) of the published theorem. Replacing the directed triple test by the symmetric H does not disturb them, since once the gates are built they use only formulas and the family assertion. No fault was found.

**Small computations.** A script written for this report checked the following.

- The equality and disjunction tests and the test "H or equality", on 8 blocks of 3 letters with no edges, random edges and all edges. Equality was tested on all pairs, the others on several thousand random arguments per case. No failure.
- The order query, built as one literal pattern and run through the greedy rule on 5 letters. The root word is rejected exactly when x < y.
- The 44-letter example, rebuilt from the text. It gives 1936 kept words, meets the deadlines and extensions, and has no broken move. Reversing row 8 sends (1,1,2) to (4,4,3), which is not kept, as the text says.

**Cited theorem.** Dimopoulos, Gitman and Nielsen, arXiv 2109.06079, Definitions 4.1 to 4.3, Proposition 4.4 and Theorem 4.5, were looked up in a web rendering of the paper, through an automated extract and not in the printed text. Condition (iii) asks, for every A ⊆ H_δ, for some κ < δ that is virtually (<δ, A)-extendible, with the image of κ above the source height. This is the form used in both directions.

## Not checked

- The proof of the published theorem was taken on trust.
- `finite.md` and `families.md` were read only for what `words.md` uses. The equivalence of the five versions in `finite.md` is not needed for this claim and gets no verdict here. The lower bound works directly from W.
- The section "One fixed graph, by a finite reduction", the controls, the "Just one destination" remark and the relaxed cap in `words.md` are outside the claim. They get no verdict.
- `graph.md`, `destinations.md`, `stages.md` and `symmetric.md` were not read.
- `virtual.md` refers to older notes on Greedy Words for the origin of its coding. Those were not read. The argument as repeated in `virtual.md` was used instead.
- `words_check.py` was read but not run. No other script of the folder was opened.

## Findings

No error and no gap. Three minor points.

1. Place: "The question", the sentence that a word outside K has an earlier neighbor "by tomorrow", with "no deadline after day n".
   Problem: minor. The sentence can be read as "a word of day n still needs an earlier kept neighbor, at no fixed time". That reading asks for the exact greedy set on the whole chain. The text itself argues, under "No deadline exception on the final day", that this is impossible for all large n. So the truth of W turns on this reading. The intended reading is that the duty lapses, and the proofs use it. The README of the folder says so in clear words.
   Repair: say "words first available on day n carry no such duty". The quotation on the principle page inherits the same wording.

2. Place: "Upper bound", third paragraph, "take a sufficiently high critical point using" Theorem 4.5(iii).
   Problem: minor. The theorem gives one κ, and a target height that it does not say is below δ. Two facts are needed and not restated: such κ are unbounded in δ, and images of ordinals stay below δ. Both are handled in `virtual.md` section 3, by adding a named ordinal and a tag for the ordinals below δ to the predicate. `words.md` points there, but its own list of predicates omits these two.
   Repair: add them to the list.

3. Place: "Lower bound", Step 3, "Take witnesses along n → ∞ for this one padded pattern per n".
   Problem: minor. The pattern exists only for n at least the fixed number d of triples, and the last m blocks are disjoint from the tag blocks only for n at least m plus the number of tags. Neither condition is stated. Both hold for all large n, which is all the ultraproduct needs.
   Repair: one clause.

## What the result depends on

- `results/woodin/partial-swaps/virtual.md`, sections 3 to 6: its three main claims are marked as checked by a second reader (Claude, claude-opus-5-6), assuming the published theorem. The equivalence of W with P is this claim combined with the third of them.
- `results/woodin/partial-swaps/families.md`, the upper proof: draft. Only its allocation of labels and its order of choosing records are used. `words.md` repeats both.
- Dimopoulos, Gitman and Nielsen, Theorem 4.5: published, on trust.

## Confidence

About 88 percent that the equivalence is proved by this text together with `virtual.md`. The remaining doubt sits almost entirely in the inherited part: the recursion that codes bounded classes, and the claim that every finite fragment of the needed schemes is met by one finite list of queries. A fragment whose queries refer to each other in a circle would change the verdict. So would a bounded definable class that no instruction codes. The parts that are new in `words.md` are short, and an error there would surprise me more.

The earlier reports on `virtual.md` are by the same model as this one. They do not count as independent of it.
