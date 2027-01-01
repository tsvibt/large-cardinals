# Report: A counterexample to rank transfer for DD

Written by Claude (claude-opus-5-6) on 2026-12-31 from `results/delayed-deletion/orbits-and-extraction/DD-transfer.md` at commit 000b7084cfae. Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model; the source does not name the version)
reader: Claude (claude-opus-5-6), a fresh job that took no part in the work
other vendor: yes
claim: ZFC proves that the proposed rank-transfer lemma for Delayed Deletion is false, even when every finite set of right operands has one transport that is exact at all inputs. The counterexample is a countable ranked monoid of masks. Every finite subset of it lies in a finite submonoid that solves all ordinary delayed-deletion squares.
verdict: holds as written

## The claim in my own words

A mask is a strictly increasing list of points of a well-order, followed forever by an end marker. Let M be a countable monoid of masks with all cuts, in which every mask has an ordinal rank. Assume that for each proper left mask L and each finite submonoid N there is a homomorphism T from N to M that lowers rank below L, carries first differences through L, and satisfies the forward and inverse square laws (equation (1) of the note).

Within one such T, the part of T(B) below ω depends only on the part of B below q, where q is the first input at which L reaches ω. There are finitely many such parts. Call L obstructed if these replies cannot be fixed once and then realized for every larger N. The proposed lemma says that an obstruction at L passes to an answer in the row of L, or at least to some left mask of lower rank.

The note builds M with exactly two obstructed masks, A and A' = P_d A. No answer to either is obstructed, and A' has the least rank among obstructed masks. So both forms of the lemma fail. This concerns monoids that satisfy the listed laws. It does not say that the monoids which a 2-huge cardinal supplies behave in this way, and it does not refute DD. The note says so too.

## Checked

I read the whole argument, sections 1 to 9, line by line.

- **Section 1.** The two forms of the first difference agree. Equation (2) follows from the first-difference law. The case of one pass is right.
- **Section 2.** The laws at inputs 0 and 1 force Y(3) = 6 and Y(5) = A(n), with first move 3. Given the two facts about generators, the word argument forces a letter D(n,t), so Y(4) = t is finite and at least n. The same holds for A'. No fixed reply to (2) survives all n. Ranks are not used here.
- **Section 3.** I checked the block maps for A, E and F on every arrow in (7), the two compositions 0→2→6 and 0→3→6, the gaps below d for E and F, and the point d. I checked multiplication, first differences, and the forward and inverse laws, including the mixed cases of low and high right operands under a high left mask.
- **Section 4.** I recomputed every table entry by hand.
- **Section 5.** I read the program and compared its rules with the text: symbols used as indices, the width test (6), the treatment of the symbols N and X, and the restricted type D.
- **Section 6.** Composition of transports along left words, clipping at v, replacement of a clipped identity, and strict descent of rank all hold, for cuts and for non-cuts.
- **Section 7.** The classification of obstructed masks is right: finite length gives a global transport, and an infinite-length mask that needs the letter A is A or A'. The rank comparison of A and A' is right.
- **Section 8.** The closure is finite, one parameter t suffices, and restriction to the set of first moves keeps the equations and the orbit of the starter.
- **Section 9.** The remarks on masks generated from one starter hold, including the rule for clipped pairs.

**Verified independently.**

- I ran the given program. It reproduces 60 types, 3,600 pairs, 315 dependencies, the printed layers, and the finite board with 33 points and 144 masks.
- I wrote a separate implementation of the block rule from the text of section 3. On 43,200 random instances of the 3,600 type pairs, each answer was a cut, the identity, or an instance of the predicted type in a strictly lower layer. One instance of each pair was also tested for the forward, inverse and first-move laws at about 400 sample points.
- On 40,000 random triples the product law and the first-difference law held at the sampled points. The layers and predicted types in these tests came from the given program.
- I closed {A, B_7, B_9} with t = 9 (72 non-cut generators) and {A, B_7, B_12, B_20} with t = 32 (80). A search over all words in these generators, with sample cuts added, found visible answers with Y(3) = 6 only with Y(4) = t and Y(5) = A(n) for the chosen n.

## Not checked

- The theorem of `DD-simultaneous.md` that 2-hugeness supplies monoids with property (1). I read its statement and sections 1 to 3. The counterexample does not use it. It is only the reason for the hypothesis.
- `DD-witnesses.md` and `DD-selection.md`, which are cited for context only. I saw only excerpts of each.
- My numerical tests use sampled points and sampled parameters. They support the hand proof and do not replace it.
- No published theorem is used in the argument, so none was looked up.

## Findings

No error and no gap. Four minor points.

1. Place: section 3, the paragraph on E ("the target block also has type ω").
   Problem: minor. The target block [ω+4, ω·2+4) has order type ω+4, not ω. The map from offset r to offset 3r still fits, because it needs only the first ω places. Nothing else uses the stated type.
   Repair: say that the target block has type ω+4 and contains all the finite offsets.
2. Place: the opening paragraph, and sections 7 and 9 ("the proposed transfer lemma").
   Problem: minor. The lemma is never stated in the note. Its two forms (descent to an answer, descent to any mask of lower rank) have to be put together from sections 1 and 7 and from section 4 of the folder's `README.md`.
   Repair: state both forms in section 1, with the definition of an obstructed row.
3. Place: section 5, the sentence on adding a finite offset to an X.
   Problem: minor. The sentence covers values that begin as X. The program also turns a value ω+j into X when the offset carries it past ω+18. That is sound for the same reason, since the next anchor bounds it, but it is not said.
   Repair: add the case.
4. Place: the opening result and section 9.
   Problem: minor, about scope. The starter makes three passes. The lemma as a general statement is refuted. A version limited to starters with more passes, or to monoids built from real embeddings, is not addressed.
   Repair: one sentence. The note already leaves the second case open.

Count: 0 errors, 0 gaps, 4 minor points.

## What the result depends on

- `check-DD-transfer.py` in the same folder (draft). The list of generators and their degrees is defined by this computation. I read it, ran it and tested its output as described above.
- Nothing else in the repository is needed for the proof. `DD-simultaneous.md` (draft) supplies the motivation, and `DD-drift.md` (draft) suggested the construction. The fact that finitely many crossing masks generate a finite monoid is proved again in section 8.

## Confidence

About 96 percent that the lemma, in the two forms above, is refuted by this example. About 94 percent that the claim on finite submonoids also holds. What would change this: an instance of two generator types whose transport is not in the listed types, a word in the generators that answers A and B_n with a value at 4 below n, or evidence that the intended lemma carried a further hypothesis that this monoid lacks.
