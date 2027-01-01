# Report: Moving words and virtually Woodin cardinals (reader a)

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/woodin/partial-swaps/words.md` at commit 4a9622ee2520. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated in the source)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work and did not see the other report on this claim
other vendor: yes
claim: ZFC proves that Moving words (W, with its size bound) is equivalent to Con(T_fin), where T_fin is ZFC with at least m virtually Woodin cardinals for each standard m, and so to the diagonal form of Partial Swaps.
verdict: holds as written

## The claim as I understood it

Fix n. One ordered finite set of letters is cut into n blocks. Letters appear on days 0 to n, and the top letter of each block is new on every day from 1 on. One set E of triples, each inside a block, decides which words (n triples in a row) are legal. For each equality pattern p on 6n positions, two legal words are joined when the larger followed by the smaller is an instance of p. We need an independent set K in which every rejected word of day l < n has an earlier kept neighbor by day l+1. For records u < v of one block, from days i < j < n with i at least 1, an interval J of labels above v gives multivalued partial maps from [u,v] to letters above v. These maps must send kept words to kept words, and each can be extended by any requested input one day later. W says that this is possible for every n at least 3, on at most 2^(2^(4n^2)) letters.

The claim has three parts.

1. W is equivalent to its version without the size bound (elementary).
2. For each n, ZFC with n virtually Woodin cardinals proves the instance at n. So Con(T_fin) implies W.
3. In ZFC, W implies Con(T_(m-1)) for every m. So W implies Con(T_fin).

The comparison with Partial Swaps then goes through Con(T_fin). It is not a direct finite reduction, and the source says so.

## Checked

**Read in full:** `words.md`; `virtual.md`, because steps 2, 3 and 5 of the lower bound and the choice of critical points in the upper bound rest on it; `families.md`; `finite.md`. I read `words_check.py` but did not run it. In `graph.md` I read section 3 only.

**Size bound.** Thinning keeps records and their dates, deadlines, endpoints of intervals, row inclusion and independence. Dates can only become later, so no new fixed letter is allowed in a move. The update for q_(l+1) counts everything that is kept. The three inequalities hold for all n at least 3. They come down to 6n ≤ n^3, 24n ≤ 2^(3n) and log_2 n ≤ 2^(n^2).

**Upper bound.**

- All intervals of labels are allotted before any greedy set is computed, so there is no circle.
- The label is the largest letter of its edge. So R_b is exactly the map carried by b, for each pair u, v to which its collection is assigned.
- Records are chosen last on each day, from the top block down. So every letter allowed to stay fixed is either below u or one of finitely many frozen letters of higher blocks. The sections of K and of legality at those letters are in the predicate before u is chosen.
- A whole finite piece is forced by one condition. So it preserves the predicates, and repeated letters go to one value.
- Strengthening that condition gives the extension in the same collection. A piece defined at v puts all labels above v, so they are new after day j.
- The number of patterns is finite, so one jump serves all of them.
- From T_n proving the instance to Con(T_fin) implying W: a false instance would be refuted by a finite computation that ZFC also verifies. This is correct and uses no soundness.

**Lower bound, step 1.** I proved each test again by hand. For x ≠ y, a third letter legal with them lies in the block of x or of y, so three tags from different blocks test equality. In the disjunction at most four blocks are occupied by the arguments, so six tags leave two free, and both values of b then fail. The chain for a disjunction of conjunctions is correct, with witnesses among the arguments and tags.

**Step 2.** One pattern is enough because source slots, target slots and target tests share symbols, and legality of the target word enforces the tests. The ignored source positions have private symbols, so they do not affect the earlier neighbors. Every transition changes the head, so the head alone decides which word is earlier. I went through the transitions for negation, order, existence, calls to earlier definitions and recursion. In each, a target that should not count is later than the source.

**Step 3.** The last m blocks, with everything lower merged into the first of them, have cofinal sequences of records. The tag blocks have standard index and lie below all those records. Two words with the same head have the same earlier neighbors, so independence gives them the same bit. The exact NOR equation follows on the union of the standard days. The equations are used only there.

**Step 4.** This is the main new point: the rows are not assumed to be functions. The kept word for "x = x" has two separate argument slots. Sending them to two offered images gives the canonical word for "y = z". It must be kept, so y = z. This is legitimate under the move rule as stated. Strict increase, and reflection from one-way preservation of a query and its negation, follow in the same way. The choice of u comes before t, as the later argument needs.

**Step 5 and the inherited construction.** With legality in place of the directed test, I went again through pairing, the reserved ordinals, coding of bounded classes, Power Set, Replacement, and the passage from the ordinal criterion to virtual Woodinness in `virtual.md`. Nothing there uses a property of the directed test that legality lacks. The family is a set of the model because its labels form an interval with endpoints, and "x goes to y at label b" is a formula in order, legality and points. The generic union is total by density. It preserves the relation because finitely many inputs have a common stronger condition. With m intervals there are m-1 proper cuts, hence T_(m-1). The diagonal closes the gap of one.

**Cited theorem.** I looked up Dimopoulos, Gitman and Nielsen, arXiv 2109.06079, Definitions 4.1 to 4.3, Proposition 4.4 and Theorem 4.5. Theorem 4.5(iii) says: for every A ⊆ H_δ there is a virtually (<δ,A)-extendible κ < δ. Definition 4.3 includes π(κ) > θ and has target (H_μ, ∈, A ∩ H_μ). This is what both directions use. Its hypothesis, δ an uncountable cardinal, is met. Unboundedly many such κ follow by adding a named ordinal to the predicate, as the source says.

**Small computations of my own.**

- The equality test, on all pairs, and the disjunction test, on 4800 samples with random edge sets in 7 blocks of 4 letters: no failure.
- The size inequalities, in exact arithmetic for the first steps at small n and in logarithms up to n = 199: no failure.
- The four-day example, from independent code: 1936 kept words, no missed deadline, no failed move or extension. With the reversed row, (1,1,2) goes to the rejected (4,4,3), as stated.

**Side claims.** I read the section on one fixed graph and found both directions correct. I also checked the three controls "no extension", "no movement requirement" and "no deadline exception". They are not needed for the claim.

## Not checked

- The last control (one destination) and the paragraph on a cap r with extra quantifiers. They rest on `destinations.md`, which I did not read. They are outside the claim.
- `finite.md` was read for context. The calibration does not use it: the upper proof gives the strongest version directly, and the lower proof uses the weakest.
- The proof of the cited theorem was taken on trust. I compared only its statement.
- The recursive compilation is described in the source, not written out as one explicit pattern. I checked each kind of transition, not a complete list.
- The implication from Con(T_fin) to Partial Swaps and back is the calibration in `virtual.md`. I read its argument as part of this work but write no separate verdict on it.

## Findings

No error and no gap. Four minor points of wording. None changes the argument.

1. Place: "The question", the sentence on "by tomorrow", "with no deadline after day n".
   Problem (minor): this can be read as "an earlier kept neighbor must exist, at any time" for words first available on day n. That reading would make K exactly greedy on the whole finite graph, which the source itself shows to be impossible for large n. The intended reading is that nothing is required of such words, or of extension requests first available on day n. The proofs and the example use the intended reading.
   Repair: say "words and requests that become available only on day n carry no requirement".
2. Place: "Upper bound", first paragraph, "Give each collection a private consecutive interval".
   Problem (minor): it is not said that the labels lie in the same block as the collection, or that letters used for no collection carry the empty map. Both are needed, for triples inside one block and for E. The first is implied by the count below δ, and the second is said in `families.md`.
   Repair: add both clauses.
3. Place: "Lower bound", step 4, "Suppose the row offers two images".
   Problem (minor): the images must lie in L, since the query bits are known to be correct only there. The row was restricted to L² just before, so this holds, but functionality of the full row in the ultraproduct is not shown.
   Repair: say "two images in L".
4. Place: "Lower bound", step 5, the use of `virtual.md`.
   Problem (minor): the reader has to replace "a in D_a" by "b in J" and the directed test by legality through two sections of another file. The list of dependencies is right, but the family assertion is never displayed as one formula.
   Repair: display it, with the order of quantifiers: for all parameters and every bound there is u, such that for all t there are v and the endpoints of J.

## What the result depends on

- `results/woodin/partial-swaps/virtual.md`, sections 3 to 6: three claims there are checked by a second reader, assuming published results of Dimopoulos, Gitman and Nielsen. The steps used here were read again for this report.
- `results/woodin/partial-swaps/families.md`, upper proof: draft. Only its method of allotting labels and its order of choices are used, and I checked both here.
- Dimopoulos, Gitman and Nielsen, arXiv 2109.06079, Proposition 4.4 and Theorem 4.5: published, proof not checked.

## Confidence

About 90 % that the equivalence holds by this argument. The remaining doubt is mostly in the long inherited construction (recursion inside one graph, then a model of ZFC), which no one has written out in full detail or formalized. A specific transition whose unwanted target is earlier than its source would change my verdict. So would an axiom instance whose bounded class cannot be coded with the finitely many instructions of a fragment.
